"""Generate one kernel-checked matrix module from an original Fourier source."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

import numpy as np

from generate_packed_fields import rounded_fields, literal

here = Path(__file__).resolve().parent
rounding = here.parent/"migration_source_rounding"
archive = here.parent/"migration_riccati_form"/"restored"
fields = {"v": ("angle",1),"w": ("angle",2),"j": ("angle",3),"c": ("witnessC",0),
          "b": ("witnessB",0),"a": ("witnessA",0),"dc": ("witnessC",1),
          "db": ("witnessB",1),"da": ("witnessA",1)}
sys.path.insert(0,str(rounding))
from replay_all import recompute


def split_rows(re, im):
    rows=[[] for _ in range(re.shape[0])]
    for j,k in zip(*np.nonzero((re!=0)|(im!=0))):
        rows[int(j)].append((int(j),int(k),int(re[j,k]),int(im[j,k])))
    return rows


BLOCK=128

def chunks(row):
    return [row[i:i+BLOCK] for i in range(0,len(row),BLOCK)] or [[]]

def fold_parts(names,op):
    acc="(0,0)"
    for name in reversed(names):
        acc=f"{op} ({name}) ({acc})"
    return acc

def bucket_code(tag, rows, standalone, blocked):
    output=[]
    signed=lambda x: 2*x if x>=0 else -2*x-1
    encode=lambda row: (row[0],row[1],signed(row[2]),signed(row[3]))
    if blocked:
        widths=[max(1,max(v).bit_length()) for v in zip(*(encode(x) for row in rows for x in row))]
        output.append(f"private def {tag}Widths : WordWidths := ⟨"+",".join(map(str,widths))+"⟩")
    for j,row in enumerate(rows):
        if blocked:
            names=[]
            for k,part in enumerate(chunks(row)):
                word=0
                for x in reversed(part):
                    for a,b in reversed(list(zip(encode(x),widths))):
                        word=(word<<b)|a
                name=f"{tag}T{j}P{k}"
                names.append(name)
                output.append(f"private def {name} : List Raw := {tag}Widths.unpack {len(part)} 0x{word:x}")
            output.append(f"private def {tag}T{j} : List Raw := "+" ++ ".join([*names,"[]"]))
        else:
            items=[f"⟨{t},{k},{r},{z}⟩" for t,k,r,z in row]
            output.append(f"private def {tag}T{j} : List Raw := [{','.join(items)}]")
    names=",".join(f"{tag}T{j}" for j in range(len(rows)))
    output.append(f"private def {tag}Bins := [{names}]")
    if standalone:
        output.append(f"def {tag} : List Raw := {tag}Bins.flatten")
    output.extend([
        f"private theorem {tag}_reconstruct : {tag}={tag}Bins.flatten := by rfl",
        f"private theorem {tag}_times : indexedTimes 0 {tag}Bins=true := by decide +kernel",
        f"#print axioms {tag}_reconstruct",""])
    return output


def generate(i, segmented=False, compact=False, standalone=False,blocked=False,memo=False):
    name=f"FourierSharedMatrix{i:03}"
    rn=f"FourierSource{i:03}"
    candidates=[p for p in [rounding,rounding/"chunked",rounding/"bulk"]
        if (p/"checked"/("Migration."+rn+"Bounds.json")).exists()]
    if not candidates and not standalone:
        raise FileNotFoundError(f"Original-data bounds for {i} still pending")
    frozen=archive/"frozen_manifest.json"
    digest=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
    assert digest(frozen)=="1b13663f65226ea8434123b97722b38871325c244c452019842bc8c4b6641773"
    pins={r["path"]:r["sha256"] for r in json.loads(frozen.read_bytes())["files"]}
    for rel in ("cheb_adapt.npz","cheb_adapt.json","riccati_path.json",f"riccati_path_witnesses/s{i:03}.npz"):
        assert digest(archive/rel)==pins[rel]
    plan=json.loads((archive/"riccati_path.json").read_bytes())["rows"][i]
    root=[plan["root_num"],plan["root_den"]]
    assert plan["i"]==i
    if candidates:
        assert json.loads((candidates[0]/(rn+"Inputs.json")).read_bytes())["root"]==root
    with np.load(archive/"cheb_adapt.npz") as f:
        arr={"angle":(f[f"r{i}"],f[f"i{i}"])}
    with np.load(archive/f"riccati_path_witnesses/s{i:03}.npz") as f:
        for k,tag in enumerate(["witnessC","witnessB","witnessA"]):
            arr[tag]=(f["R"][:,k],f["I"][:,k])
    den=json.loads((archive/"cheb_adapt.json").read_bytes())["spatial_scale"]
    T,K=[max(re.shape[j]-1 for re,_ in arr.values()) for j in (0,1)]
    bits=192
    S=8*K+1
    d=(8*(T*S+K)).bit_length()
    ns=f"MigrationGeometry.NormalJacobi.Rounding.Input.Shared{i:03}"
    group,offset=divmod(i-46,20)
    imports=(["import Migration.FourierArithmeticTransfer","import Migration.FourierPackedCounts",
              f"import Migration.RiccatiRoundingRows{group:02}"] if standalone else [f"import Migration.{rn}Bounds"])
    code=["import Migration.FourierBucketBlocks" if blocked else "import Migration.FourierTimeBuckets",
          "import Migration.FourierIntegerLiteral" if memo else "import Migration.CrossRawLiteral",*imports,
          "", "noncomputable section",f"namespace {ns}",
          ("open CrossRaw FourierWitness" if standalone else f"open Source{i:03} CrossRaw FourierWitness"),
          "set_option maxHeartbeats 0","set_option maxRecDepth 100000","set_option Elab.async false",""]
    rows={tag:split_rows(re,im) for tag,(re,im) in arr.items()}
    for tag,bins in rows.items():
        code.extend(bucket_code(tag,bins,standalone,blocked))
    if standalone:
        code.extend([f"def certifiedRow : Row := sourceRows{group:02}[{offset}]'(by decide)",
            "theorem row_passes : certifiedRow.passes=true := by",
            f"  apply List.all_eq_true.mp passes{group:02}","  exact List.getElem_mem _",""])
        for field,(tag,order) in fields.items():
            divisor=den if tag=="angle" else plan["witness_den"]
            code.extend([f"def {field}Spec : Spec := ⟨{order},{root[0]},{root[1]},{divisor},4398046511104⟩"])
            cs=es=0
            for j,entries in enumerate(rows[tag]):
                c,e,_=recompute(entries,order,root,divisor)
                cs+=c;es+=e
                theorem=f"private theorem {field}_mass_{j} : pureCounts {field}Spec {tag}T{j}=({c},{e}) := by"
                if blocked:
                    pieces=chunks(entries)
                    for idx,part in enumerate(pieces):
                        a,b,_=recompute(part,order,root,divisor)
                        code.append(f"private theorem {field}_mass_{j}_{idx} : pureCounts {field}Spec {tag}T{j}P{idx}=({a},{b}) := by decide +kernel")
                    expr=fold_parts([f"pureCounts {field}Spec {tag}T{j}P{k}" for k in range(len(pieces))],"addCounts")
                    code.extend([theorem,f"  simp only [{tag}T{j},pureCounts_append]",f"  change {expr}=_",
                        "  rw ["+",".join(f"{field}_mass_{j}_{k}" for k in range(len(pieces)))+"]","  decide +kernel"])
                else:
                    code.append(theorem+" decide +kernel")
            n=len(rows[tag])
            e="(0,0)"
            for j in reversed(range(n)):
                e=f"addCounts (pureCounts {field}Spec {tag}T{j}) ({e})"
            names=",".join(f"{field}_mass_{j}" for j in range(n))
            code.extend([f"private theorem {field}_counts : pureCounts {field}Spec {tag}=({cs},{es}) := by",
                f"  simp only [{tag},{tag}Bins,List.flatten_cons,List.flatten_nil,pureCounts_append]",
                f"  change {e}=_",f"  rw [{names}]","  decide +kernel",
                f"private theorem {field}_fits : fits {field}Spec {tag} certifiedRow.denominator certifiedRow.{field}=true := by",
                f"  rw [←pureFits_eq,pureFits,{field}_counts]","  decide +kernel",""])
    code.extend(["def source : CertifiedSource where",
        "  arrays := ⟨angle,witnessC,witnessB,witnessA,vSpec.rootNum,vSpec.rootDen,vSpec.sourceDen,cSpec.sourceDen⟩",
        "  row := certifiedRow","  row_passes := row_passes","  valid := by","    intro k","    cases k with"])
    code.extend(f"    | {field} => exact {field}_fits" for field in fields)
    code.append("")
    for field,(tag,order) in fields.items():
        re,im=arr[tag]
        vals=rounded_fields(re,im,order,root,den if tag=="angle" else plan["witness_den"],2**42)
        if not compact:
            full=sorted(((T+t)*S+K+k,v) for (t,k),v in vals.items())
            number=[literal(bits,[(p,z[j]) for p,z in full]) for j in (0,1)]
            code.extend([f"private def {field}Number : ℤ×ℤ := ({number[0]},{number[1]})",""])
        if segmented:
            for t in range(T+1):
                row=sorted((K+k,v) for (j,k),v in vals.items() if j==t)
                sn=[literal(bits,[(p,z[j]) for p,z in row]) for j in (0,1)]
                theorem=f"private theorem {field}_slice_{t} : bucketStrip {bits} {K} {field}Spec (({tag}Bins[{t}]?).getD [])={field}Slice{t} := by"
                if blocked and t<len(rows[tag]):
                    pieces=chunks(rows[tag][t])
                    n=len(pieces)
                    for idx,part in enumerate(pieces):
                        positions={u for _,k,_,_ in part for u in (k,-k)}
                        coords=[(p,v) for p,v in row if p-K in positions]
                        sub=[literal(bits,[(p,z[j]) for p,z in coords]) for j in (0,1)]
                        code.extend([f"private def {field}Slice{t}P{idx} : ℤ×ℤ := ({sub[0]},{sub[1]})",
                            f"private theorem {field}_slice_{t}_{idx} : bucketStrip {bits} {K} {field}Spec {tag}T{t}P{idx}={field}Slice{t}P{idx} := by decide +kernel"])
                    target=fold_parts([f"{field}Slice{t}P{k}" for k in range(n)],"add")
                    lhs=fold_parts([f"bucketStrip {bits} {K} {field}Spec {tag}T{t}P{k}" for k in range(n)],"add")
                    code.extend([f"private def {field}Slice{t} : ℤ×ℤ := {target}",theorem,
                        f"  change bucketStrip {bits} {K} {field}Spec {tag}T{t}=_",
                        f"  simp only [{tag}T{t},bucketStrip_append]",f"  change {lhs}=_",
                        "  rw ["+",".join(f"{field}_slice_{t}_{k}" for k in range(n))+"]","  rfl"])
                else:
                    code.extend([f"private def {field}Slice{t} : ℤ×ℤ := ({sn[0]},{sn[1]})",theorem+" decide +kernel"])
        if compact:
            expr="(0,0)"
            for t in reversed(range(T+1)):
                expr=f"add (temporal {bits} {S} {T} {t} {field}Slice{t}) ({expr})"
            code.extend([f"private def {field}Number : ℤ×ℤ := {expr}",""])
        code.extend([f"private theorem {field}_packed : fieldPack {bits} {S} {T} {K} {field}Spec {tag}={field}Number := by",
          f"  rw [fieldPack_from_buckets _ _ _ _ _ _ _ {tag}_reconstruct {tag}_times]"])
        if segmented:
            expr="(0,0)"
            for t in reversed(range(T+1)):
                expr=(f"add (temporal {bits} {S} {T} {t} (bucketStrip {bits} {K} {field}Spec "
                      f"(({tag}Bins[{t}]?).getD []))) ({expr})")
            code.extend([f"  change {expr}=_","  rw ["+",".join(f"{field}_slice_{t}" for t in range(T+1))+"]"])
        if not compact:
            code.append("  decide +kernel")
        else:
            code.append("  rfl")
        code.append(f"#print axioms {field}_packed")
        code.append("")
        if memo:
            code.extend([f"private def {field}Saved : ℤ×ℤ := (closedInt% ({field}Number.1),closedInt% ({field}Number.2))",
                f"private theorem {field}_saved : {field}Number={field}Saved := by",
                "  apply Prod.ext <;> decide +kernel",""])
    operations={"top":("norm0",["v","w","j","dc","b"],""),"low":("norm1",["v","da","b","a"],"F^2*"),
                "cross":("normX",["db","c","b","a"],"40*F^2*")}
    for op,(entry,keys,scale) in operations.items():
        raw=" ".join(f"(p {key}Spec {fields[key][0]})" for key in keys)
        nums=" ".join(key+("Saved" if memo else "Number") for key in keys)
        rewrites=[f"{key}_packed" for key in keys]
        if memo:rewrites.extend(f"{key}_saved" for key in keys)
        code.extend([f"private theorem {op}_eq : source.{op}Input {bits} {S} {T} {K}=",
          f"    {op}Value F (place {bits} ({T}*{S}+{K})) {nums} := by",
          f"  let p:=fieldPack {bits} {S} {T} {K}",f"  change {op}Value _ _ {raw}=_",
          "  dsimp only [p]","  rw ["+",".join(rewrites)+"]",""])
        if memo:
            code.extend([f"private def {op}Word := {op}Value F (place {bits} ({T}*{S}+{K})) {nums}",
                f"private def {op}Real : ℤ := closedInt% ({op}Word.1)",
                f"private def {op}Imag : ℤ := closedInt% ({op}Word.2)",
                f"private theorem {op}_real : {op}Word.1={op}Real := by decide +kernel",
                f"private theorem {op}_imag : {op}Word.2={op}Imag := by decide +kernel",""])
        code.extend([f"theorem {op}_norm : {scale}matrixNorm {bits} {d} (source.{op}Input {bits} {S} {T} {K})=source.row.{entry} := by",
          f"  rw [{op}_eq]"])
        if memo:
            code.extend([f"  change {scale}(fastNorm {bits} {d} {op}Word.1+fastNorm {bits} {d} {op}Word.2)=_",
                f"  rw [{op}_real,{op}_imag]"])
        code.extend(["  decide +kernel",""])
    code.extend(["theorem weights : ResidualWeights source := by",
        f"  apply source.weights_of_matrix_norms {bits} {S} {T} {K} {d} (by decide)",
        f"    (fun k=>by unfold CertifiedSource.fieldBox;cases k <;> decide +kernel) (by decide) (by decide)",
        "    (by decide +kernel) (by decide +kernel) (by decide +kernel) top_norm low_norm cross_norm","",
        "theorem zero_modes : source.arrays.realZero=true := by decide +kernel","",
        "theorem periodic_bound (t : ℝ) (z d e : ℝ→ℝ) (hz : ∀y,HasDerivAt z (d y) y)",
        "    (hd : ∀y,HasDerivAt d (e y) y) (he : Continuous e)",
        "    (ends : z source.arrays.period=z 0) (ends' : d source.arrays.period=d 0) :",
        "    (∫y in (0:ℝ)..source.arrays.period,squareForm 0 (source.arrays.spatial .v t y)",
        "      (source.arrays.spatial .w t y) (source.arrays.spatial .j t y) (z y) (d y) (e y)+",
        "      (1/40-(source.row.charge:ℝ)/MixedCertificate.scale)*((z y)^2+(d y)^2))",
        "      ≤ ∫y in (0:ℝ)..source.arrays.period,(z y)^2 :=",
        "  source.periodic_spectrum zero_modes weights t z d e hz hd he ends ends'","",
        f"end {ns}",f"#print axioms {ns}.periodic_bound",""])
    (here/(name+".lean")).write_bytes("\n".join(code).encode())
    return name


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("sources",nargs="+",type=int)
    cli.add_argument("--segmented",action="store_true")
    cli.add_argument("--compact",action="store_true",help="assemble large field values from verified time slices")
    cli.add_argument("--standalone",action="store_true",help="include the raw field enclosures and import no source-specific bounds")
    cli.add_argument("--blocked",action="store_true",help="verify the raw counts and spatial sums in blocks of 128 coefficients")
    cli.add_argument("--memo",action="store_true",help="kernel-check integer literals at the field and matrix arithmetic boundaries")
    cli.add_argument("--inputs",type=Path,help="directory containing the original frozen Fourier archive")
    cli.add_argument("--output",type=Path,help="destination for the generated Migration modules")
    cli.add_argument("--check",action="store_true")
    args=cli.parse_args()
    if args.inputs:
        archive=args.inputs.resolve()
    if args.output:
        here=args.output.resolve()
        here.mkdir(parents=True,exist_ok=True)
    for i in args.sources:
        assert 46<=i<=226
        name=generate(i,args.segmented or args.compact or args.blocked,args.compact or args.blocked,args.standalone,args.blocked,args.memo)
        print(name,flush=True)
        if args.check:
            if args.output:
                subprocess.run(["lake","build","Migration."+name],cwd=here.parent,check=True)
            else:
                env=dict(os.environ,MIGRATION_BULK_SOURCE="zero")
                subprocess.run([sys.executable,str(rounding/"check.py"),name],check=True,env=env)

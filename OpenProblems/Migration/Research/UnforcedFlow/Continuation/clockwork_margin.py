"""Conditional margin and two-derivative smoothing test. Python standard library.

Run from the workspace with python -B clockwork_margin.py. To check the
auxiliary coefficients themselves, pass --archive PATH/TO/unforced_release.
This file reads flux_budget.py alongside it, the three Lean tables, and the
seven archived comparison tables loaded by check_tube.py.
No input is modified. Arithmetic after loading the decimal data is rational.
Indices i count forward half-panels, j=453-i count reverse half-panels.

This is a feasibility calculation. Its hypotheses include the reference
Riccati margins, the reference bounds V*, W*, J*, U* on the same physical
curve and label, the launch errors in these quantities, the source and
peak bounds, and the analytic heat estimates. The optional archive check directly validates the auxiliary Fourier
mass bounds and both layers' temporal row counts. The peak follows
from Funding and the temporal degree bound by ClockworkPeak.lean.
The output is not a proof that the actual orbit satisfies a tube.

All curvature derivatives below are dimensionless in the local root scale.
Write d=v-v*, A=v^2-v*^2, δw=w-w*. Starting with the reference square of
Square.zh.md, make the changes b+=7A/4 and c+=d w*. The matrix increments are
  G11: A,   G01: d w* - 7a A/4,
  G00: d j* - δw^2/2 + A*(5(v^2+v*^2)/4 - 7b*/2 - 49A/16).
Alternatively c+=d(w+w*)/2 replaces d w* by d(w+w*)/2 and the first two
terms of G00 by d(j+j*)/2. The reported ratios are losses divided by the
supplied diagonal-dominance margin. Strict inequalities need ratio < 1.

The enlarged tube uses |d| <= 4e-5, |δw| <= .03 and |j| <= 8. A central
difference on the full periodic lift gives |δw|^2 <= 2 sup|d| sup|j-j*|.
For a fixed bound |a|<=8, |b|<=7, tighten |d| to 3.2e-5 at i=446,447.
Alternatively use |a|,|b|<=4 on the final 22 half-panels and the same
curvature threshold everywhere. The shift_two_zones_tail test bounds
the reference curvature by 7/4 up to i=431 and 3/2 thereafter. It uses
only lower margins 1/100 and 1/250 in the respective zones. Its output
also gives the loss ratios relative to the finer per-panel margins.
Diagnostics also test looser boxes.

For U = r D(w^2-v^4/2)-vw in root units, D the centered primitive on the
2π circle, use w^2-w*^2 = (d(w+w*))' - d(j+j*) with the derivative in
root units. The undifferentiated product minus the change of vw is
d w* - v* δw. Its subtracted mean costs at most sup|d|(W+W*).
The primitive norm is bounded by 4. This uses only a reference U bound,
not validity of the old tight box for the true solution.

The trial's third angular derivative is estimated on a window 1e-6/r^4.
On a full window apply the second heat derivative to d and the undifferentiated
heat operator to j*. For a younger launch use its initial J* plus 1e-7.
Use H0<=1.4, H2<=sqrt(2) H1^2<=2 by splitting the window in two,
4 H3 (1e-6)^(1/4)<=.13. The Jacobi estimates then use only the field
and its second derivative. Numerical constants in the heat and beta
estimates are upper-bound inputs, not proved by the script. The assumed
native-clock factors are .99 and 1.005. As in check_tube.py, the physical
source integral and the panel width times its supremum are bounded
separately. The peak hypothesis is stronger than an RMS bound alone.
"""
import argparse
import ast
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from runpy import run_path
import struct
from zipfile import ZipFile


MANIFEST = "1b13663f65226ea8434123b97722b38871325c244c452019842bc8c4b6641773"
EPS, DW, JET = Q(4, 10**5), Q(3, 100), Q(8)
SEAM = Q(1, 10**7)
N = 454


def read_witness(archive, roots):
    """Exact abs(real)+abs(imag) for each coefficient. No FFT or NumPy."""
    manifest = (archive / "manifest.json").read_bytes()
    assert sha256(manifest).hexdigest() == MANIFEST
    hashes = {x["path"]:x["sha256"] for x in json.loads(manifest)["files"]}

    def read(name):
        buf = (archive/name).read_bytes()
        assert sha256(buf).hexdigest() == hashes[name]
        return buf

    meta = json.loads(read("riccati_path.json"))["rows"]
    assert len(meta) == len(roots) == N//2
    out = []
    for i, (m, ref) in enumerate(zip(meta, roots)):
        assert m["i"] == ref["i"] == i
        assert Q(m["root_num"],m["root_den"]) == Q(ref["root_num"],ref["root_den"])
        degree, width = m["degree"]+1, m["spatial_degree"]+1
        denom = m["witness_den"]
        assert denom == 2**42
        sums = [0,0,0]  # slots c, b, a in certify_riccati.py
        with ZipFile(BytesIO(read(f"riccati_path_witnesses/s{i:03d}.npz"))) as z:
            for component in ("R", "I"):
                raw = z.read(component+".npy")
                assert raw[:8] == b"\x93NUMPY\x01\x00"
                start = 10 + int.from_bytes(raw[8:10],"little")
                header = ast.literal_eval(raw[10:start].decode("ascii"))
                assert header == {"descr":"<i8","fortran_order":False,"shape":(degree,3,width)}
                assert len(raw)-start == 8*degree*3*width
                for t in range(degree):
                    for slot in (1,2):
                        entry = struct.unpack_from(f"<{width}q",raw,start+8*(3*t+slot)*width)
                        if component == "I":
                            assert entry[0] == 0
                        sums[slot] += 2*sum(map(abs,entry))-abs(entry[0])
        a,b = Q(sums[2],denom), Q(sums[1],denom)
        assert a <= 8 and b <= 7
        assert i < 216 or max(a,b) <= 4
        out.extend([(a,b)]*2)
    counts = {}
    for layer in ("radau_tight_slabs","correct_early_slabs"):
        lengths=set()
        for i in range(len(meta)):
            with ZipFile(BytesIO(read(f"{layer}/s{i:03d}.npz"))) as z:
                names=[n for n in z.namelist() if n.startswith("tail") and n.endswith(".npy")]
                assert set(names)=={"tail0.npy","tail1.npy"}
                for name in names:
                    raw=z.read(name)
                    assert raw[:8]==b"\x93NUMPY\x01\x00"
                    start=10+int.from_bytes(raw[8:10],"little")
                    h=ast.literal_eval(raw[10:start].decode("ascii"))
                    l,width=h["shape"]
                    assert l<=15 and h["descr"]=="<c16" and len(raw)-start==16*l*width
                    lengths.add(l)
        counts[layer]=sorted(lengths)
    return out,counts


def loss(row, eps, dw2, a, b):
    v,w,j = row["v"],row["w"],row["j"]
    A = eps*(2*v+eps)
    cross = eps*w + Q(7,4)*a*A
    diag = eps*j + dw2/2 + A*(Q(5,4)*((v+eps)**2+v*v)+Q(7,2)*b+Q(49,16)*A)
    return (cross + max(A,diag))/row["margin"]


def symmetric(row, eps, dw, jt, a, b):
    v,w,j = row["v"],row["w"],row["j"]
    A = eps*(2*v+eps)
    cross = eps*(w+dw/2) + Q(7,4)*a*A
    diag = eps*(j+jt)/2 + A*(Q(5,4)*((v+eps)**2+v*v)+Q(7,2)*b+Q(49,16)*A)
    return (cross + max(A,diag))/row["margin"]


def shift_cost(v, a, b):
    """Reference W<=1.5, J<=2.5 and uniform error EPS."""
    z = EPS*(2*v+EPS)
    return (EPS*Q(3,2)+Q(7,4)*z*a+DW**2/2+EPS*Q(5,2)
            +z*(Q(5,4)*((v+EPS)**2+v*v)+Q(7,2)*b+Q(49,16)*z))


def run(elementary, lean, archive):
    orig = run_path(str(elementary/"check_tube.py"))
    saved = orig["check"]()
    assert saved["count"] == N
    src, geo, caps, heat, roots, mesh, _ = orig["load"]()
    up, root, exp_up = (orig[k] for k in ("up","root","exp_upper"))
    guard, scale = orig["guard"], orig["scale"]
    assert scale == 2**160 and guard == Q(1000001,10**6)
    flux = run_path(str(Path(__file__).with_name("flux_budget.py")))
    E, load, ts, knots = flux["tables"](lean)
    assert knots == mesh["knots"] and ts == mesh["time_scale"]
    witness,counts = read_witness(archive, roots["rows"]) if archive else (None,None)
    H0,H1,H3 = [x*guard for x in heat["heat_L1"]]
    assert H0 <= Q(14,10) and 2*H1**4 <= 4 and (4*H3)**4/10**6 <= Q(13,100)**4
    Hinf = heat["heat_L2_to_infty"]
    assert guard*Hinf[0] <= Q(213,100) and guard*Hinf[2] <= Q(3,4)
    times = [Q(0)]
    fields, trends, factors, recent = [], {}, [], []
    path, first = Q(0), flux["INITIAL"]

    def add(key, x):
        assert isinstance(x,(int,Q)) and x >= 0
        trends.setdefault(key,[]).append(x)

    for i in range(N):
        k,side = divmod(i,2)
        s = src["rows"][k]["sub"][side]
        c, g, m = (r["rows"][i] for r in (caps,geo,heat))
        r = c["root"]
        h = Q(knots[k+1]-knots[k],2*ts)
        times.append(times[-1]+h)
        past = m["past"]
        assert past == 0 or Q(99,100)*(times[i]-times[past])*r**4 > Q(1001,10**6)
        v,w,j = [x*guard for x in c["reference"]]
        a0,b0 = c["curvature_box"]
        vr,wr,_ = c["reference"]
        # Conditional recovery of the pre-perturbation margin. The old code
        # subtracts an upward rounded loss and divides the remainder by
        # 1.0000001. The extra guard goes in the conservative direction.
        oldloss = max((2*wr+b0)*b0/2+5*(vr+a0)**3*a0,Q(5,2)*(2*vr+a0)*a0)
        oldloss += Q(7,2)*(vr*b0+(wr+b0)*a0)
        margin = (c["remaining_margin"]+oldloss)/guard
        assert margin > 0
        a,b = witness[i] if witness else (Q(8),Q(7))
        V,W = v+EPS,w+DW
        U = c["U"]*guard+4*r*EPS*(JET+j+2*V**3)+EPS*(W+2*w)+v*DW
        nonlinear = Q(3,2)*V**2*W+V*U
        floor = 8*(1+(min(E[i])-Q(1,100))/4)**4
        cap = 8/(1-(max(E[i])+Q(1,100))/4)**4
        assert Q(15,2) <= floor <= cap <= 15
        row = dict(r=r,v=v,w=w,j=j,V=V,W=W,U=U,N=nonlinear,floor=floor,margin=margin)
        fields.append(row)

        # The old angular load exactly matches the Lean numerator, including
        # the guarded geometric correction. New budgets use 5/4 of that load.
        lo,hi = g["rho_low"]/guard, g["rho_high"]*guard
        ang = guard*s["angular_rms"]
        first += hi*ang
        G = up(first/lo)
        raw = [(guard*x+orig["small"])*r**n for n,x in enumerate(c["reference"],1)]
        close = h*G*flux["shape"](*raw)
        weight = hi*root(hi*(1+G))
        base = up(weight*(ang+close))
        assert load[i] == scale*base
        avg = Q(5,4)*base
        peak = 195*avg
        factors.append(exp_up(Q(1005,1000)*h*r**4))
        path = up(factors[i]*(path+avg))
        near = root(Q(100,99)/h,8)
        recent.append([up(peak*near**z*Q(8,8-z)) for z in (1,5)])

        # Rebuild all smoothing coefficients on the enlarged boxes. No old
        # C_n or old estimates for the differentiated Jacobi field enter.
        region = fields[past:i+1]

        def envelope(key,p):
            return up(max(t[key]*(t["r"]/r)**p for t in region))

        ratio = up(max(t["r"]/r for t in region))
        V0,W0,U0,N0 = (envelope(k0,p) for k0,p in (("V",1),("W",2),("U",3),("N",4)))
        Jbase = envelope("j",3)+SEAM*ratio**3
        Jout = up(Q(14,10)*Jbase+2000*EPS*ratio+Q(13,100)*N0)
        J0 = JET*ratio**3
        P = Q(5,2)*V0**2
        B = U0+5*V0*W0
        Y = 3*W0**2+4*V0*J0+Q(3,2)*V0**4
        d = m["scaled_window"]
        assert 0 < d <= Q(1,1000)
        q = root(d,8)
        half = Q(43,100)
        t1 = half*P*Q(22,7)*q**4
        t2 = half*B*Q(6,5)*q**6
        assert t1+t2 < Q(4,5)
        Jxx = up((half+t2+2*half*Y*d)/(1-t1-t2))
        inv = up(Q(1002,1000)/min(z["floor"] for z in region))
        rt = root(inv)
        l2 = up(rt*path)
        far = root(r**4/d,8)
        extra = [Q(0),Q(0)]
        gain = Q(1)
        for k0 in range(i,past-1,-1):
            gain = up(gain*factors[k0])
            for z in (0,1):
                extra[z] += gain*recent[k0][z]
        jets = []
        # B(1/2,3/4) <= 2.4 above. The last two columns below bound
        # B(1/2,1-a_n), B(3/4,1-a_n), a_n=(2n+1)/8.
        for idx,(z,H,p1,p2) in enumerate(((1,Q(213,100),Q(218,100),Q(3,2)),
                                            (5,Q(3,4),Q(4),Q(16,5)))):
            C = up(H*(1+P*Jxx*p1*q**4+B*(1+Jxx)*p2*q**6/2+Y*d*Q(8,8-z)))
            jets.append(up(C*(far**z*l2+rt*extra[idx])))
            add("heat_C"+str((z-1)//2),C)
        p0,p2 = jets
        ell = up(inv*V*r*l2)
        epsilon = up(SEAM+V*ell+inv*(p2+(V*r)**2*p0)/r+(w+SEAM)*Q(88,7)*r*ell)
        # A single moving base point, cf. shifted_estimate in ClockworkEstimate.
        # Its periodic tangential oscillation costs pi, in place of 4*pi.
        # Here we use W from the current admissible set rather than w+SEAM.
        new_gap = up(SEAM+V*ell+inv*(p2+(V*r)**2*p0)/r+W*Q(22,7)*r*ell)
        assert new_gap < Q(29,10**6)
        add("translated_error",new_gap)
        # This tightened threshold is needed only for the global 8,7 test.
        eps_i = Q(32,10**6) if i in (446,447) else EPS
        fixed = (Q(4),Q(4)) if i>=432 else (Q(8),Q(7))
        assert 2*EPS*(JET+j) < DW**2
        assert Jout < JET and ell < Q(1,1000) and epsilon < eps_i
        assert loss(row,eps_i,DW**2,8,7) < 1
        assert loss(row,EPS,DW**2,*fixed) < 1
        assert v <= Q(1731,1000) and w <= Q(3,2) and j <= Q(5,2)
        assert i < 432 or v <= Q(3,2)
        add("reference_tail_v",v if i>=432 else Q(0))
        for name,cap_v in (("row",v),("2",Q(2)),("1731",Q(1731,1000)),
                           ("1750",Q(7,4)),("two_zones",Q(3,2) if i>=432 else Q(7,4))):
            for suffix,params in (("global",(8,7)),("tail",fixed)):
                add("shift_"+name+"_"+suffix,shift_cost(cap_v,*params)/margin)
        level = Q(1,250) if i>=432 else Q(1,100)
        assert shift_cost(Q(3,2) if i>=432 else Q(7,4),*fixed) < level < margin
        if witness:
            assert a <= fixed[0] and b <= fixed[1]
            add("witness_a",a)
            add("witness_b",b)
            add("witness_a_tail",a if i>=432 else Q(0))
            add("witness_b_tail",b if i>=432 else Q(0))
        for name,val in (("V",V),("W",W),("U",U),("N",nonlinear),("Jout",Jout),
                         ("heat_absorb",t1+t2),("Jxx",Jxx),("log_length",ell),
                         ("curvature_error",epsilon),("error_to_tight_box",epsilon/eps_i),
                         ("margin",margin),("Landau_sq_ratio",2*EPS*(JET+j)/DW**2),
                         ("uniform_box_global_ab",loss(row,EPS,DW**2,8,7)),
                         ("tight_box_global_ab",loss(row,eps_i,DW**2,8,7)),
                         ("uniform_box_tail_ab",loss(row,EPS,DW**2,*fixed)),
                         ("computed_dw03",loss(row,epsilon,Q(3,100)**2,8,7)),
                         ("computed_dw05",loss(row,epsilon,Q(5,100)**2,8,7)),
                         ("computed_landau4_J12",loss(row,epsilon,4*epsilon*(12+j),8,7)),
                         ("computed_landau2_J12",loss(row,epsilon,2*epsilon*(12+j),8,7)),
                         ("computed_symmetric_J12",symmetric(row,epsilon,Q(1,5),12,8,7))):
            add(name,val)
        if witness:
            for key,dw2 in (("witness_dW03",Q(3,100)**2),("witness_dW05",Q(5,100)**2),
                            ("witness_landau4_J12",4*epsilon*(12+j))):
                add(key,loss(row,epsilon,dw2,a,b))

    def extreme(xs,minimize=False):
        assert len(xs)==N
        v = min(xs) if minimize else max(xs)
        idx = xs.index(v)
        return {"lower" if minimize else "upper":orig["decimal"](v,not minimize,17),
                "forward":idx,"reverse":N-1-idx}

    return dict(scope="Conditional rational diagnostics. This does not prove a true-solution tube.",
        half_panels=N,source="5/4 of LabelLoad for the integral, 195 times that for width times peak",
        hashes=orig["FILES"],manifest_sha256=MANIFEST if witness else None,
        witness_checked=bool(witness), temporal_lengths=counts,
        assumptions_if_no_witness="|a|<=8 and |b|<=7. The alternative tail test assumes 4,4 at i>=432.",
        minimum_margin=extreme(trends["margin"],True),
        first_432_margin_lower=orig["decimal"](min(trends["margin"][:432]),False,17),
        two_zone_cost_upper=[orig["decimal"](shift_cost(v,a,b),True,17)
                             for v,a,b in ((Q(7,4),8,7),(Q(3,2),4,4))],
        maxima={k:extreme(v) for k,v in trends.items()},
        failures={k:sum(x>=1 for x in v) for k,v in trends.items()
                  if k.startswith(("uniform_","tight_","computed_","witness_d","witness_landau","shift_"))})


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    here = Path(__file__).resolve().parent
    project = here.parents[2] / "outputs" / "open-problems" / "Migration"
    if here.parent.name == "UnforcedFlow":
        project = here.parents[2]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--elementary",type=Path,default=project/"Research"/"UnforcedFlow"/"Elementary")
    parser.add_argument("--lean",type=Path,default=project/"Migration")
    parser.add_argument("--archive",type=Path,help="Optional unforced_release folder")
    args = parser.parse_args()
    print(json.dumps(run(args.elementary,args.lean,args.archive),indent=2))


if __name__ == "__main__":
    main()

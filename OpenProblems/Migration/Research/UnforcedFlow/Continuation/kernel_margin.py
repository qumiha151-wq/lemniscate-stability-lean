"""Conditional arithmetic for the improved periodic heat estimates.
Run with the same options as clockwork_margin.py. The L1 and L2 constants
are proved in KernelPeriodic.lean, without a Gamma function evaluation.
The analytic smoothing and comparison along actual orbits remain assumptions.
The precomputed records supply only the mesh of windows and their past indices
in the new smoothing step. Raw input checking is optional. This uses the archive parser of clockwork_margin.py.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from runpy import run_path

EPS, DW, JET = Q(2, 10**5), Q(19, 1000), Q(6)
SEAM = Q(1, 10**7)
N = 454

def run(elementary, lean, archive):
    orig = run_path(str(elementary/"check_tube.py"))
    src, geo, caps, heat, roots, mesh, _ = orig["load"]()
    up, root, exp_up = (orig[k] for k in ("up","root","exp_upper"))
    guard, scale = orig["guard"], orig["scale"]
    assert scale == 2**160 and guard == Q(1000001,10**6)
    flux = run_path(str(Path(__file__).with_name("flux_budget.py")))
    E, load, ts, knots = flux["tables"](lean)
    assert knots == mesh["knots"] and ts == mesh["time_scale"]
    prev = run_path(str(Path(__file__).with_name("clockwork_margin.py")))
    witness,counts = prev["read_witness"](archive, roots["rows"]) if archive else (None,None)
    # L1 norms and h^(1/2) times normalized L2 norms.
    L1=[Q(7,5),Q(26,25),Q(41,50),Q(73,100)]
    L2=[Q(32,25),Q(33,50),Q(12,25),Q(21,50)]
    assert (4*L1[3])**4/10**6 < Q(93,1000)**4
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
        assert r>=Q(9,2) and m["scaled_window"] <= (r/25)**4 and Q(1,10**6)<=(r/25)**4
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
        Jout = up(L1[0]*Jbase+1000*L1[2]*EPS*ratio+Q(93,1000)*N0)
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
        for idx,(z,H,p1,p2) in enumerate(((1,L2[0],Q(218,100),Q(3,2)),
                                            (5,L2[2],Q(4),Q(16,5)))):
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
        assert new_gap < EPS
        add("scaled_mesh_fourth",max(d,Q(1,10**6))/r**4)
        add("translated_error",new_gap)
        assert Jout < JET and ell < Q(1,1000)
        assert v <= Q(7,4) and w <= Q(3,2) and j <= Q(5,2)
        assert EPS*460+(JET+j)/920 < DW
        assert a <= 8 and b <= 7
        assert Q(7479,2000000) < Q(1,250) < margin
        for key,val in (
                ("V",V),("W",W),("U",U),("N",nonlinear),("Jout",Jout),
                ("heat_absorb",t1+t2),("Jxx",Jxx),("log_length",ell),
                ("untranslated_error",epsilon),("margin",margin),
                ("gradient_bound",EPS*460+(JET+j)/920),
                ("matrix_cost_ratio",Q(7479,2000000)/margin)):
            add(key,val)
        if witness:
            add("witness_a",a)
            add("witness_b",b)

    def extreme(xs,minimize=False):
        assert len(xs)==N
        v = min(xs) if minimize else max(xs)
        idx = xs.index(v)
        return {"lower" if minimize else "upper":orig["decimal"](v,not minimize,17),
                "forward":idx,"reverse":N-1-idx}

    return dict(scope="Conditional rational diagnostics. This does not prove a true-solution tube.",
        half_panels=N,source="5/4 of LabelLoad for the integral, 195 times that for width times peak",
        hashes=orig["FILES"],manifest_sha256=prev["MANIFEST"] if witness else None,
        witness_checked=bool(witness),temporal_lengths=counts,
        assumptions_if_no_witness="|a|<=8, |b|<=7, at most 15 temporal tail terms.",
        minimum_margin=extreme(trends["margin"],True),
        constants=dict(curvature=str(EPS),gradient=str(DW),second=str(JET),
            required_margin="1/250", L1=list(map(str,L1)), L2=list(map(str,L2))),
        maxima={k:extreme(v) for k,v in trends.items()})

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

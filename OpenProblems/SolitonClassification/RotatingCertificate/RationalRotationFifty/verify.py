"""Independently check shadowing, contraction and pitch variation at the rational return."""
import json
from math import isqrt
from trajectory import arb, ctx, digest, here, matrix_norm, source
from flint import arb_mat


def field(state):
    k,u,p,q,b,_ = state
    return [8*u, -k**3/16-p/8-b*q/8, -k*q, 1+k*p, arb(0), k]


def verify():
    if not __debug__:
        raise RuntimeError("Use ordinary Python assertion checking.")
    ctx.dps = 85
    seed = json.loads((here/"frozen.json").read_bytes())
    assert seed["target_turns"] == [-51, 50]
    reports = [json.loads((here/name).read_bytes()) for name in ("plus.json","minus.json")]
    k,p,half,alpha,b = map(arb,seed["center"])
    e,g = map(arb,seed["phase"])
    K = I = arb(20000)
    L, A, H, T = map(arb,(18,90,4,32))
    r, R = arb("1e-30"), arb("1e-42")
    Ru = 2*r
    h = half/4000
    assert 29 < half-r and half+r < 30 and h < arb(".008")
    assert arb(".0447") < b-r and b+r < arb(".0448")
    assert 3*arb(9)**2/16+(1+arb(".2")+9)/8 < L
    assert 3*arb(9)/8+arb(1)/4 < H
    assert L <= 3*A/10 and H/2 <= 3*A/100 and arb(1)/16 <= A/1000
    speeds = [40,47,81,82]
    assert 8*arb(5) <= 40 and arb(9)**3/16+arb(9)/8+arb(".2")*9/8 < 47
    assert 9*9 <= 81 and 1+9*9 <= 82 and 82 < A
    C, E = I*H*K*K/2, K*R
    variation_error = arb(0)
    for rep,sign in zip(reports,[1,-1]):
        assert (rep["sign"],rep["n"],rep["order"],rep["dps"]) == (sign,4000,60,85)
        assert rep["center"] == digest(here/"frozen.json")
        assert rep["own"] == digest(here/"trajectory.py") and rep["kernel"] == digest(source)
        assert arb(rep["maxK"])*(L*h).exp() < K and arb(rep["maxI"])*(L*h).exp() < I
        for outer,inner,speed in zip([9,5,9,9],rep["maxState"],speeds):
            assert outer-arb(inner)-h*speed > arb(".05")
        assert arb(rep["maxState"][4])+r < arb(".2")
        sigma = arb(rep["initialRound"])+I*arb(rep["xjump"])
        jump = I*arb(rep["mjump"])
        assert (sigma+T*C*R**2)*jump.exp() < R
        assert (r+sigma+T*C*Ru**2)*jump.exp() < Ru
        assert jump < arb(".25") and (T*I*H*K*K*Ru+2*jump).exp() < 2
        assert (L*r).exp() < 2 and K*Ru+A*r < arb("1e-18")
        variation_error = variation_error.max(K*(T*I*H*K*K*R+jump).expm1())
    derivative_error = 16*(variation_error+L*E)
    hess = 16*(T*(4*K)*(4*I)*H*(4*K)**2+2*L*(4*K)+L*A)
    init = arb_mat(6,5)
    init[0,0] = init[2,1] = init[4,4] = 1
    init[1,3], init[3,3] = e/8,g
    assert matrix_norm(init) <= 1
    ep = [[arb(x) for x in rep["endpoint"]] for rep in reports]
    Y = [arb_mat([[arb(x) for x in row] for row in rep["matrix"]]) for rep in reports]
    fp,fm = map(field,ep)
    rawJ = (Y[0]-Y[1])*init
    for i in range(6):
        rawJ[i,2] = fp[i]+fm[i]
    rows,weights = [0,1,2,3,5],[1,8,1,1,1]
    J = arb_mat([[w*rawJ[i,j]+arb(0,derivative_error) for j in range(5)] for i,w in zip(rows,weights)])
    rawF = [w*(ep[0][i]-ep[1][i]) for i,w in zip(rows,weights)]
    rawF[-1] += 2*arb.pi()*51/50
    F = arb_mat([[x+arb(0,16*E)] for x in rawF])
    inverse = J.inv()
    B = arb_mat([[inverse[i,j].mid() for j in range(5)] for i in range(5)])
    eye = arb_mat([[int(i == j) for j in range(5)] for i in range(5)])
    assert abs(B.det()) > 0
    bn = matrix_norm(B)
    lip = matrix_norm(eye-B*J)+bn*hess*r
    eta = matrix_norm(B*F)
    assert lip < arb(".01") and eta+lip*r < r, (lip,eta)
    assert 8*field([k,alpha*e/8,p,alpha*g,b,arb(0)])[1]+arb(0,8*L*r) < -200
    assert 2*(half+r)*L/4 < 300
    gaps = reports[0]["primeChecks"]
    primes = [d for d in range(2,301) if all(d%i for i in range(2,isqrt(d)+1))]
    assert set(gaps) == {str(d) for d in primes}
    for d in primes:
        assert gaps[str(d)]["node"] == (16000+d)//(2*d) and arb(gaps[str(d)]["gap"]) > 0
    delta = arb("1e-37")
    rad = (eta+bn*2*arb.pi()*delta)/(1-lip)
    assert eta+bn*2*arb.pi()*delta+lip*r < r
    Jfamily = arb_mat([[J[i,j]+arb(0,hess*rad) for j in range(5)] for i in range(5)])
    slope = 2*arb.pi()*Jfamily.inv()[4,4]
    assert abs(slope) > 0, slope
    report = dict(status="Validated using real ball arithmetic and analytic ODE estimates.",
                  target_turns=[-51,50], primitive_blocks=50, primitive_turning=-51,
                  interval_pitch=["0.0447","0.0448"], variation_in_turns="1e-37",
                  db_dturn=slope.str(64), lip=lip.str(64), eta=eta.str(64),
                  root_displacement=(eta/(1-lip)).str(64), family_displacement=rad.str(64),
                  hessian=hess.str(64), inverse_norm=bn.str(64), kernel_sha256=digest(source),
                  files={name:digest(here/name) for name in ["frozen.json","trajectory.py","verify.py","plus.json","minus.json"]})
    (here/"certificate.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    verify()

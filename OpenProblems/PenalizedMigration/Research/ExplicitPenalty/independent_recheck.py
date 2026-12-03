"""Replay the positive-penalty margin from the frozen free-flow source tables."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--inputs",type=Path,required=True)
parser.add_argument("--output",type=Path,required=True)
args=parser.parse_args()
hashes={}
class Rounded:
    def __init__(self,s):
        a,b=Q(s),Q(float(s))
        self.lo,self.hi=min(a,b),max(a,b)
def lower(x): return x.lo if isinstance(x,Rounded) else Q(x)
def upper(x): return x.hi if isinstance(x,Rounded) else Q(x)
def data(n):
    raw=(args.inputs/(n+".json")).read_bytes()
    hashes[n]=sha256(raw).hexdigest()
    return json.loads(raw,parse_float=Rounded)
def ceil18(x): return -((-x.numerator*10**18)//x.denominator)
def floor18(x): return x.numerator*10**18//x.denominator

layout=data("radau_tight")["rows"]
knots=data("cheb_adapt")
ric=data("riccati_certified")["rows"]
ref=data("correct_early_geometry")["rows"]
caps=data("curvature_caps")["rows"]
ker=data("jacobi_smoothing")["rows"]
free=data("correct_early_unforced_tube")
end=data("correct_early_endpoint")
assert len(layout)==len(ric)==227 and len(ref)==len(caps)==len(ker)==len(free["rows"])==454
assert free["all_454_pass"] and end["all_454_pass"]
cost=Q(8,5)
mu=Q(1,2**66)
clock=1/((1-Q(1,10**9))**4*(1-Q(4,1000)))
loads=[]
positions=[]
angles=[]
metrics=[]
rates=[]
for i,(mesh,spec) in enumerate(zip(layout,ric)):
    assert mesh["i"]==spec["i"]==i and len(mesh["sub"])==2
    r=Q(spec["root_num"],spec["root_den"])
    for j,part in enumerate(mesh["sub"]):
        n=2*i+j
        f,c,k,g=ref[n],caps[n],ker[n],free["rows"][n]
        assert all((row["i"],row["j"])==(i,j) for row in (f,c,k,g)) and g["passed"]
        dt=Q(knots["knots"][i+1]-knots["knots"][i],knots["time_scale"])*(Q(*part["end"])-Q(*part["begin"]))
        assert dt>0 and upper(f["g"])<Q(1,10**9)
        assert lower(f["rho_low"])*(1-Q(1,10**9))>1
        rho=upper(f["rho_high"])
        cv,cw=upper(c["V"]),upper(c["W"])
        launch=mu*rho**4*r*cv
        share=max(launch/lower(f["weighted_source_sup"]),dt*launch/lower(f["weighted_source_integral"]))
        assert share+1<cost
        loads.append(share)
        physical=rho*Q(1002,1000)
        assert clock*(1+mu*physical**2*cv**2/(2*r**2))<Q(1005,1000)
        du=4*mu*physical**2*(r*cv)**2
        positions.append(r**3*upper(c["U"])+du)
        angles.append(r**4*upper(c["N"])+mu*physical**2*r**2*cw+r*cv*du)
        metrics.append(physical)
        h=k["past"]
        assert 0<=h<=n
        assert max(positions[h:])<r**3*lower(k["U"]) and max(angles[h:])<r**4*lower(k["N"])
        V,W=upper(k["V"]),upper(k["W"])
        shift=mu*max(metrics[h:])**2/r**2
        P,B,C=map(lower,k["scaled_coefficients"])
        assert Q(5,2)*V**2+shift<P and upper(k["U"])+5*V*W<B
        assert 3*W**2+4*V*upper(k["J"])+Q(3,2)*V**4+shift*V**2<C
        rates.append(tuple(cost*upper(v) for v in g["ratios"]))
assert max(max(q) for q in rates)<1
den=end["denominator"]
late=Q(end["last_reference_height_lower"],den)-cost*Q(end["true_endpoint_position_error_upper"],den)
early=Q(end["first_height_upper"],den)
assert early<Q(9,40)<late
result=dict(intervals=len(loads),source_multiplier=[cost.numerator,cost.denominator],penalty=[1,2**66],
            denominator=10**18,extra_source_ratio_upper=ceil18(max(loads)),
            maximum_component_ratios_upper=[ceil18(x) for x in map(max,zip(*rates))],
            terminal_height_lower=floor18(late),height_separation_lower=floor18(late-early),files=hashes)
args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
print(result["intervals"],result["extra_source_ratio_upper"],result["height_separation_lower"])

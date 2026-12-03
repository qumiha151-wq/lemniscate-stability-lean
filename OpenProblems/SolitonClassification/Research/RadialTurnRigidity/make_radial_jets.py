"""Emit termwise product-rule certificates for the finite physical Taylor jet."""
from pathlib import Path
from radial_turn_polynomials import curvature, radius, k, q, p, v, b, d, m, poly, verify

verify()
head = '''import SolitonClassification.OneSignCurvature
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Physical curvature and squared-radius derivatives at radial turns.
The zeroth period is allowed, so whole trajectories need no positive period. -/
noncomputable section
namespace ClosedSimilarity.RadialTurns
variable {a b L : ℝ} (u : PeriodicSupportProfile a b L)
'''
out = [head]


def coeff(c):
    return f'({c.numerator} / {c.denominator} : ℝ)' if c.denominator != 1 else f'({c} : ℝ)'


def power(s, n):
    return f'{s}^{n}' if n != 1 else s


def terms(f, t, all_one=True):
    for mon, c in sorted(f.items(), reverse=True):
        params = [power(x,n) for n,x in zip(mon[4:],'ab') if n]
        coords = [(x,n) for n,x in zip(mon[:4],'kvpq') if n]
        fixed = ([coeff(c)] if c != 1 or (not params and not coords) else [])+params
        pieces = fixed + [power(f'u.{x} {t}',n) for x,n in coords]
        val = ' * '.join(pieces)
        factors = [f'(hasDerivAt_const {t} ({" * ".join(fixed)}))'] if fixed else []
        for x,n in coords:
            base = f'(u.d{x} {t})'
            factors.append(f'({base}.pow {n})' if n > 1 else base)
        deriv = factors[0]
        for z in factors[1:]:
            deriv = '('+deriv+'.mul '+z+')'
        yield val,deriv


def val(f,t):
    return ' + '.join(x[0] for x in terms(f,t)) or '0'


def quotient_at_flat(f):
    quotient = poly(0)
    for mon,c in f.at_turn(True).items():
        n=list(mon)
        while n[0] and n[2]:
            n[0]-=1
            n[2]-=1
            quotient += type(f)({tuple(n):c})
            c=-c
    assert f.at_turn(True)==quotient*m
    return quotient


for name,seq in [('radius',radius),('curvature',curvature)]:
    for n,f in enumerate(seq):
        out += [f'private def {name}{n} (t : ℝ) : ℝ :=\n  '+val(f,'t')+'\n']
    for n in range(len(seq)-1):
        out += [f'private theorem {name}Deriv{n} (t : ℝ) : HasDerivAt ({name}{n} u) ({name}{n+1} u t) t := by']
        if name=='curvature' and n==0:
            out.append('  exact u.dk t\n')
            continue
        names=[]
        for i,(_,deriv) in enumerate(terms(seq[n],'t')):
            names.append(f'h{i}')
            out += [f'  have h{i} := {deriv}']
        total=names[0]
        for h in names[1:]:
            total='('+total+'.add '+h+')'
        out+= [f'  convert {total} using 1 <;> first | rfl | (dsimp [{name}{n},{name}{n+1}]; ring)\n']
    fn='(fun t=>u.p t^2+u.q t^2)' if name=='radius' else 'u.k'
    out += [f'private theorem {name}Iter0 : iteratedDeriv 0 {fn}={name}0 u := by funext t; simp [{name}0]']
    for n in range(1,len(seq)):
        out += [f'private theorem {name}Iter{n} : iteratedDeriv {n} {fn}={name}{n} u := by',
                f'  rw [show ({n}:ℕ)={n-1}+1 by decide,iteratedDeriv_succ,{name}Iter{n-1}]',
                f'  exact funext fun t=>({name}Deriv{n-1} u t).deriv']


def theorem(name, equations, stationary=False, flat=False):
    out.append('\ntheorem '+name+' (t : ℝ) (hq : u.q t=0)'+
               (' (hv : u.v t=0)' if stationary else '')+
               (' (hm : 1+u.k t*u.p t=0)' if flat else '')+' :')
    claimed=[]
    proofs=[]
    for coord,n,target,targettext in equations:
        seq=curvature if coord=='curvature' else radius
        fn='u.k' if coord=='curvature' else '(fun s=>u.p s^2+u.q s^2)'
        claimed.append(f'iteratedDeriv {n} {fn} t = {targettext}')
        diff=seq[n]-target
        rules=[]
        if any(mon[3] for mon in seq[n]):
            rules.append('hq')
        if stationary and any(mon[1] for mon in seq[n]):
            rules.append('hv')
        lines=[f'    rw [{coord}Iter{n}]',f'    dsimp [{coord}{n}]']
        if rules:
            lines.append('    simp only ['+','.join(rules)+']')
        if flat and quotient_at_flat(diff):
            quotient=val(quotient_at_flat(diff),'t')
            lines.append(f'    linear_combination ({quotient})*hm')
        else:
            lines.append('    ring')
        proofs.append('\n'.join(lines))
    out.append('    '+' ∧\n    '.join(claimed)+' := by')
    if len(claimed)>1:
        out.append('  refine ⟨'+','.join('?_ ' for _ in claimed)+'⟩')
    for proof in proofs:
        out.append('  · '+proof[4:] if len(claimed)>1 else '\n'.join(x[2:] for x in proof.splitlines()))


theorem('ordinary_radius_jets',[
    ('radius',2,2*m,'2*(1+u.k t*u.p t)'),
    ('radius',3,2*p*v,'2*u.p t*u.v t')])
theorem('stationary_curvature_cubic',[
    ('curvature',3,-b*m,'-b*(1+u.k t*u.p t)')],True)
theorem('flat_radius_and_curvature_jets',[
    ('radius',4,2*p*d,'2*u.p t*(-(u.k t)^3/2-a*u.p t)'),
    ('radius',5,0,'0'),
    ('radius',7,-2*b*p**2*d,'-2*b*(u.p t)^2*(-(u.k t)^3/2-a*u.p t)'),
    ('curvature',2,d,'-(u.k t)^3/2-a*u.p t'),
    ('curvature',3,0,'0'),
    ('curvature',5,-b*p*d,'-b*u.p t*(-(u.k t)^3/2-a*u.p t)')],True,True)
out += ['\n#print axioms flat_radius_and_curvature_jets','end ClosedSimilarity.RadialTurns','']
Path(__file__).with_name('RadialTurnJets.lean').write_bytes('\n'.join(out).encode())

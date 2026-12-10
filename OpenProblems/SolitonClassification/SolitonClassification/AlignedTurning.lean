import SolitonClassification.AlignedInflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ClosedSimilarity.ClosedUnitFrenetCurve
variable (C:ClosedUnitFrenetCurve)

private theorem odd_period_zero {f:ℝ→ℝ} {L t:ℝ} (per:Function.Periodic f L)
    (sym:∀s,f (2*t-s)= -f s) : (∫s in (0:ℝ)..L,f s)=0 := by
  let l:=t-L/2
  let r:=t+L/2
  have zero: (∫s in l..r,f s)= -(∫s in l..r,f s) := by
    calc
      _ = ∫s in l..r,f (2*t-s) := by
        rw [intervalIntegral.integral_comp_sub_left,show 2*t-r=l by dsimp [l,r];ring,
          show 2*t-l=r by dsimp [l,r];ring]
      _ = _ := by simp_rw [sym];rw [intervalIntegral.integral_neg]
  have eq:=per.intervalIntegral_add_eq 0 l
  rw [zero_add,show l+L=r by dsimp [l,r];ring] at eq
  linarith

/-- A single band with no shortening forces every noncircular physical
profile to have zero turning and half-turn symmetry about its generator
center. The two antipodal arclength parameters visit that center. -/
theorem aligned_noncircle_halfturn {a b x₀ y₀ ε:ℝ} (ha:0<a) (pos:0<ε)
    (shape:∀s,C.positionForce s= -a*(-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s)-
      b*((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (align:∀s,|C.positionCurvature s|<ε→0≤C.positionCurvature s*C.positionForce s)
    (noncircle:¬∃K:ℝ,∀s,C.positionCurvature s=K) :
    b=0 ∧ (∫s in (0:ℝ)..C.period,C.positionCurvature s)=0 ∧
      ∃t:ℝ,C.positionCurvature t=0 ∧ C.v t≠0 ∧ C.x t=x₀ ∧ C.y t=y₀ ∧
        C.x (t+C.period/2)=x₀ ∧ C.y (t+C.period/2)=y₀ ∧
        ∀s,C.x (2*t-s)=2*x₀-C.x s ∧ C.y (2*t-s)=2*y₀-C.y s := by
  let u:=C.lowBendingRecenter x₀ y₀
  have ef:u.positionForce=C.positionForce:=by rw [u.positionForce_eq,C.positionForce_eq];rfl
  have law:∀s,u.positionForce s= -a*u.normalSupport s-b*u.tangentSupport s:=fun s=>ef ▸ shape s
  let z:=u.centeredSupportProfile law
  have fk (s:ℝ):z.k s=C.positionCurvature s:=by rw [C.positionCurvature_eq];rfl
  have ff (s:ℝ):z.force s=C.positionForce s:=(law s).symm.trans (congrFun ef s)
  have za (s:ℝ) (h:|z.k s|<ε) : 0≤z.k s*z.force s := by
    rw [fk,ff];exact align s ((fk s) ▸ h)
  have nc:¬∃K:ℝ,∀s,z.k s=K:=fun ⟨K,h⟩=>noncircle ⟨K,fun s=>(fk s).symm.trans (h s)⟩
  obtain ⟨b0,t,kt,vt,p,q⟩:=z.aligned_noncircle_center ha C.period_pos pos za nc
  have kt_sym (s:ℝ):z.k (2*t-s)= -z.k s := (z.centered_inflection_reflection t kt p q s).1
  have mom:=odd_period_zero z.periodic_k kt_sym
  have un:=C.unit t
  change -u.x t*u.ty t+u.y t*u.tx t=0 at p
  change u.x t*u.tx t+u.y t*u.ty t=0 at q
  change u.tx t^2+u.ty t^2=1 at un
  have xx:u.x t=0 := by linear_combination u.tx t*q-u.ty t*p-u.x t*un
  have yy:u.y t=0 := by linear_combination u.ty t*q+u.tx t*p-u.y t*un
  have sy (s:ℝ) : C.x (2*t-s)=2*x₀-C.x s ∧ C.y (2*t-s)=2*y₀-C.y s := by
    have ⟨x,y⟩:=u.position_center_inflection_halfturn law xx yy kt s
    change C.x (2*t-s)-x₀= -(C.x s-x₀) at x
    change C.y (2*t-s)-y₀= -(C.y s-y₀) at y
    constructor <;> linarith
  have ⟨ax,ay⟩:=sy (t-C.period/2)
  rw [show 2*t-(t-C.period/2)=t+C.period/2 by ring] at ax ay
  have px:=C.periodic_x (t-C.period/2)
  have py:=C.periodic_y (t-C.period/2)
  rw [show t-C.period/2+C.period=t+C.period/2 by ring] at px py
  refine ⟨b0,?_,t,(fk t).symm.trans kt,vt,sub_eq_zero.mp xx,sub_eq_zero.mp yy,by linarith,by linarith,sy⟩
  change (∫s in (0:ℝ)..C.period,z.k s)=0 at mom
  simpa only [fk] using mom

/-- Every noncircular profile of nonzero turning, including pure dilators,
has a shortening open arc at arbitrarily small curvature. -/
theorem nonzero_turn_shortens_near_inflections {a b x₀ y₀:ℝ} (ha:0<a)
    (shape:∀s,C.positionForce s= -a*(-(C.x s-x₀)*C.ty s+(C.y s-y₀)*C.tx s)-
      b*((C.x s-x₀)*C.tx s+(C.y s-y₀)*C.ty s))
    (noncircle:¬∃K:ℝ,∀s,C.positionCurvature s=K)
    (turn:(∫s in (0:ℝ)..C.period,C.positionCurvature s)≠0) {ε:ℝ} (pos:0<ε) :
    ∃s:ℝ, ∀ᶠ t in 𝓝 s, |C.positionCurvature t|<ε ∧ C.positionCurvature t*C.positionForce t<0 := by
  have bad:∃s,|C.positionCurvature s|<ε ∧ C.positionCurvature s*C.positionForce s<0 := by
    by_contra! none
    exact turn (C.aligned_noncircle_halfturn ha pos shape none noncircle).2.1
  obtain ⟨s,small,neg⟩:=bad
  have ck:Continuous C.positionCurvature:=C.positionCurvature_eq.symm ▸ C.continuous_k
  have cf:Continuous C.positionForce:=C.positionForce_eq.symm ▸ C.continuous_force
  exact ⟨s,(ck.abs.continuousAt.eventually_lt continuousAt_const small).and
    ((ck.mul cf).continuousAt.eventually_lt continuousAt_const neg)⟩

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.aligned_noncircle_halfturn
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.nonzero_turn_shortens_near_inflections

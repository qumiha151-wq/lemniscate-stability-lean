import SolitonClassification.Limits.RotationParity
import SolitonClassification.Limits.ScaledProfile

/-! # Reconstruct a rotating period from the four physical support coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


/-- The period u is expressed in slow arclength. -/
structure SupportLap (u : ℝ) : Prop where
  positive : 0<u
  k : Function.Periodic p.c.k (p.A*u)
  v : Function.Periodic p.c.v (p.A*u)
  normal : Function.Periodic p.c.normalSupport (p.A*u)
  tangent : Function.Periodic p.c.tangentSupport (p.A*u)

def multiplier (u : ℝ) := p.slow.T u/p.slow.T 0

theorem frame_ne (x : ℝ) : p.slow.T x≠0 :=
  norm_ne_zero_iff.mp (by rw [p.slow.unit];norm_num)

theorem multiplier_unit (u : ℝ) : ‖p.multiplier u‖=1 := by
  rw [multiplier,norm_div,p.slow.unit,p.slow.unit,div_one]

theorem reconstruct (x : ℝ) :
    p.X x=((p.c.tangentSupport x:ℂ)+(p.c.normalSupport x:ℂ)*Complex.I)*p.T x := by
  rw [show (p.c.tangentSupport x:ℂ)+(p.c.normalSupport x:ℂ)*Complex.I=p.X x*conj (p.T x) by
    apply Complex.ext <;> simp [ClosedUnitFrenetCurve.tangentSupport,ClosedUnitFrenetCurve.normalSupport,
      X,T,ClosedUnitFrenetCurve.lowBendingCurve]]
  have j : ‖p.T x‖=1 := p.c.lowBendingCurve.tangent_unit _
  rw [mul_assoc,mul_comm (conj (p.T x)),Complex.mul_conj,Complex.normSq_eq_norm_sq,j,one_pow,
    Complex.ofReal_one,mul_one]

theorem arc_shift (t u : ℝ) : p.arcAt (t+u)=p.arcAt t+p.A*u := by unfold arcAt;ring

theorem frame_return {u : ℝ} (j : p.SupportLap u) (t : ℝ) :
    p.slow.T (t+u)=p.multiplier u*p.slow.T t := by
  let f (x : ℝ) := p.slow.T (x+u)/p.slow.T x
  have d (x : ℝ) : HasDerivAt f 0 x := by
    apply (((p.slow.dT _).scomp x ((hasDerivAt_id' x).add_const u)).div
      (p.slow.dT x) (p.frame_ne x)).congr_deriv
    have h : p.slow.K (x+u)=p.slow.K x := by
      change p.c.k (p.arcAt (x+u))/p.A=p.c.k (p.arcAt x)/p.A
      rw [p.arc_shift,j.k _]
    simp only [h,one_smul,Function.comp_apply]
    ring
  have e := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) t 0
  simp only [f,zero_add] at e
  exact (div_eq_iff (p.frame_ne t)).mp e

theorem returns {u : ℝ} (j : p.SupportLap u) :
    Returns p.slow.Y p.slow.W u (p.multiplier u) := by
  refine ⟨j.positive,p.multiplier_unit _,fun t => ?_,fun t => ?_⟩
  · have v := p.frame_return j t
    change p.T (p.arcAt (t+u))=p.multiplier u*p.T (p.arcAt t) at v
    change p.X (p.arcAt (t+u))/p.A=p.multiplier u*(p.X (p.arcAt t)/p.A)
    rw [p.reconstruct,p.reconstruct (p.arcAt t),v,p.arc_shift,j.tangent _,j.normal _]
    ring
  rw [Motion.W,Motion.W,p.frame_return j]
  simp only [slow,p.arc_shift,j.k _,j.v _]
  ring

theorem w_period {u : ℝ} (j : p.SupportLap u) : Function.Periodic p.slow.w u := by
  intro t
  rw [Motion.w,Motion.w,(p.returns j).wp t,norm_mul,p.multiplier_unit,one_mul]

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.frame_return
#print axioms ClosedSimilarity.Limits.Profile.returns
#print axioms ClosedSimilarity.Limits.Profile.w_period

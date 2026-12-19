import SolitonClassification.Limits.NoWrap
import SolitonClassification.Limits.TurnReturn

/-! # Winding comparison on a closed physical period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem compare_turn (w : ∀ t, 0<p.slow.w t) {f : ℝ → ℝ} (c : Continuous f)
    (z : f 0=0) (k : spin (f 1)=1)
    (h : ∀ t∈Icc (0:ℝ) 1,
      p.slow.e (p.length*t) ≠ -(spin (f t)*p.slow.e 0)) :
    p.rotation=f 1 := by
  let g (t : ℝ) := p.heading (p.length*t)-p.heading 0-f t
  have u : Continuous g :=
    (((p.heading_cont w).comp (continuous_const.mul continuous_id')).sub continuous_const).sub c
  have b (x : ℝ) : p.slow.e (p.length*x)=spin (g x)*(spin (f x)*p.slow.e 0) := by
    unfold g
    rw [←mul_assoc,spin_sub,←p.direction_sub (w 0) (w (p.length*x))]
  have a : spin (g 1)=1 := by
    have r := b 1
    rw [k,mul_one,one_mul] at r
    have v : p.slow.e p.length=p.slow.e 0 := by
      simpa only [Motion.e,Motion.w,zero_add] using
        congrArg (fun z : ℂ => z/(‖z‖:ℂ)) (p.stress_closed 0)
    rw [v] at r
    exact mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [p.slow.e_unit (w 0)];norm_num :
      ‖p.slow.e 0‖≠0)) (r.symm.trans (one_mul _).symm)
  have j := no_wrap u (by simp [g,z]) (fun x i e => h x i
    (by rw [b x,e,neg_one_mul])) a
  have t := p.physical_step 0
  rw [zero_add] at t
  simp only [g,mul_one,t] at j
  linarith

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.compare_turn

import SolitonClassification.Mirror.PhaseReading

/-! # Constant integer increment for a continuous lifted direction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem spin_shift {f : ℝ → ℝ} {a : ℝ} (h : Continuous f)
    (e : ∀ t, spin (f (t+a))=spin (f t)) :
    ∃ m : ℤ, ∀ t, f (t+a)=f t+m*(2*π) := by
  let g t := f (t+a)-f t
  have c : Continuous g := (h.comp (continuous_id'.add continuous_const)).sub h
  have k (t : ℝ) : spin (g t)=1 := by
    apply mul_right_cancel₀ (show spin (f t)≠0 from Complex.exp_ne_zero _)
    unfold g
    rw [spin_sub,e,one_mul]
  obtain ⟨m,x⟩ := spin_integral.mp (k 0)
  refine ⟨m,fun t => ?_⟩
  have b (s : ℝ) : spin (g (t*s)-g 0)=1 := by
    rw [←mul_one (spin _),←k 0,spin_sub,k,k]
  have z := no_wrap (f:=fun s => g (t*s)-g 0)
    ((c.comp (continuous_const.mul continuous_id')).sub continuous_const)
    (by simp) (fun s _ => by rw [b];norm_num) (b _)
  rw [mul_one,sub_eq_zero,x] at z
  exact (sub_eq_iff_eq_add'.mp z)

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.spin_shift

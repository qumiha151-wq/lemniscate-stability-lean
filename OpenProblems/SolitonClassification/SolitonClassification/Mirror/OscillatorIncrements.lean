import SolitonClassification.Mirror.SpinIncrements

/-! # Every positive period of the normalized oscillator gives a positive integer phase shift -/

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

theorem cycle_shift {f : ℝ → ℝ} {a : ℝ} (d : 0<a) (h : Continuous f) (r : StrictMono f)
    (e : Function.Periodic (M ∘ f) a) (u : Function.Periodic (V ∘ f) a) :
    ∃ m : ℕ, 0<m ∧ ∀ t, f (t+a)=f t+m*cycle := by
  have c : Continuous BernoulliGeometry.angle :=
    continuous_iff_continuousAt.mpr fun x => (BernoulliGeometry.angle_deriv _).continuousAt
  obtain ⟨n,q⟩ := spin_shift (a:=a) (c.comp h) (fun t => read_spin (e t) (u t))
  simp only [Function.comp_apply] at q
  have i := angle_order (r (lt_add_of_pos_right 0 d))
  rw [q] at i
  have v : 0<n := by
    exact_mod_cast pos_of_mul_pos_left (show 0<(n:ℝ)*(2*π) by linarith) (by positivity)
  refine ⟨n.toNat,by omega,fun t => angle_order.injective ?_⟩
  rw [q,cycle,repeat_angle Minimum.clock_step n.toNat,←Int.cast_natCast,Int.toNat_of_nonneg v.le]

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.cycle_shift

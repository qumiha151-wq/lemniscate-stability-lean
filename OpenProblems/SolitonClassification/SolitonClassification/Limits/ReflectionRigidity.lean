import SolitonClassification.Limits.ReflectField
import SolitonClassification.Limits.SingleUniqueness

/-! # Every short orbit close to a circular state is reversible and has zero pitch -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem mirror_period {f : ℝ → State} {T : ℝ} (u : Function.Periodic f T) :
    Function.Periodic (mirror f) T := by
  intro t
  rw [mirror,mirror,neg_add_rev,add_comm,←sub_eq_add_neg,u.sub_eq]

theorem Near.mirror {f : ℕ → ℝ → State} {q : ℝ} (a : Near f (circle q)) :
    Near (Phased.mirror ∘ f) (circle q) := by
  intro δ p
  filter_upwards [a δ p] with n k
  intro t
  simpa [Phased.mirror,flip,X,Y,W,A,B,circle,Prod.dist_eq,Real.dist_eq] using k (-t)

theorem single_reflection {r : ℕ → ℝ} {f : ℕ → ℝ → State} {q : ℝ}
    (h : Tendsto r atTop atTop) (j : q^2=3*γ)
    (x : Near f (circle q)) (a : ∀ n, Trajectory (r n) (f n))
    (u : ∀ n, Function.Periodic (f n) (tick (r n))) :
    ∀ᶠ n in atTop, f n=mirror (f n) :=
  single_unique h j x x.mirror a (fun n => (a n).reverse) u (fun n => mirror_period (u n))
    (fun n => by simp [mirror,flip,A]) (fun n => ⟨0,by simp [mirror,flip,W]⟩)

theorem pitch_zero {f : ℝ → State} (h : f=mirror f) :
    B (f 0)=0 ∧ X (f 0)=0 := by
  have e := congrFun h 0
  rw [mirror,neg_zero] at e
  have i : B (f 0)= -B (f 0) := congrArg B e
  have k : X (f 0)= -X (f 0) := congrArg X e
  constructor <;> linarith

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.single_reflection
#print axioms ClosedSimilarity.Limits.Phased.pitch_zero

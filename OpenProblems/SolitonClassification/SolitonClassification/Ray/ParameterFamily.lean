import SolitonClassification.Ray.ShootingBounds

/-! # Joint continuity of the slow fields on families of successful radial shots -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Varying {L q c : ℝ} {X : Type} [TopologicalSpace X] (z : X → Run L q c) : Prop where
  r : Continuous (fun y => (z y).R)
  k : Continuous (fun y => (z y).x.k 0)
  f : Continuous (fun y => (z y).x.F 0)
  seed : ∀ y, family ((z y).x.k 0) ((z y).x.F 0) = (z y).x

namespace Varying

variable {L q c : ℝ} {X : Type} [TopologicalSpace X] {z : X → Run L q c} (h : Varying z)
include h

theorem time {t : X → ℝ} (s : Continuous t) : Continuous (fun y => (z y).time (t y)) :=
  (h.r.pow 3).mul (continuous_const.add s)

theorem inputs {t : X → ℝ} (s : Continuous t) :
    Continuous (fun y => (z y).motion.K (t y)) ∧
    Continuous (fun y => (z y).motion.J (t y)) ∧
    Continuous (fun y => (z y).motion.F (t y)) ∧
    Continuous (fun y => (z y).x.θ ((z y).time (t y))) ∧
    Continuous (fun y => (z y).x.G ((z y).time (t y))) := by
  have a := kC h.k h.f (h.time s)
  have b := vC h.k h.f (h.time s)
  have d := FC h.k h.f (h.time s)
  have e := angleC h.k h.f (h.time s)
  have g := GC h.k h.f (h.time s)
  simp only [h.seed] at a b d e g
  have n (y) (i : ℕ) := pow_ne_zero i (z y).pos.ne'
  exact ⟨a.div (h.r.pow 3) (fun y => n y 3), b.div (h.r.pow 6) (fun y => n y 6),
    d.div (h.r.pow 3) (fun y => n y 3),e,g⟩

theorem stress {t : X → ℝ} (s : Continuous t) : Continuous (fun y => (z y).motion.w (t y)) := by
  obtain ⟨a,b,_⟩ := h.inputs s
  have e (y) : (z y).motion.w (t y) = √(((z y).motion.K (t y)^2/2)^2 + (z y).motion.J (t y)^2) := by
    rw [← Motion.w_sq,Real.sqrt_sq ((z y).motion.w_nn _)]
  simp_rw [e]
  exact ((((a.pow 2).div_const 2).pow 2).add (b.pow 2)).sqrt
end Varying

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Varying.inputs
#print axioms ClosedSimilarity.Limits.Ray.Varying.stress

import SolitonClassification.Ray.RadialWindow

/-! # Uniform signed exit for curvature-face parameters -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

def limitTime (L a q : ℝ) := 9*q^2*L^4/((a/2/L)^2/2)

structure Mark (x : Shot) (L R q : ℝ) : Prop extends Strip x L R q where
  tip : (x.jet R).u = q

namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem side {X : Type} {c d R : X → ℝ} {t : X} {r σ : ℝ}
    (one : σ^2 = 1) (f : σ*c t = a) (k : |c t| ≤ a) (v : |d t| ≤ a/1000)
    (p : limitTime L a q < R t) (h : Window.Hit (guide c d) L (2*q) R t r) :
    σ*guide c d t r = 2*q := by
  have n := b.launch.box _ _ k v
  have z := b.strip n h.1.1 h.2.1
  have l := b.launch.pos
  have w : 0 < L := by linarith [b.base]
  obtain ⟨u,s⟩ := b.enter n one (by simpa using f) (by simpa using v)
  have j : 0 < (a/2/L)^2/2 := by positivity
  have y : r < R t := (z.lifetime j s).trans_lt p
  have o : 0 < σ*guide c d t r := by
    rw [guide,Shot.read _ (b.base.trans h.1.1)]
    exact z.orientation u (j.trans_le s)
  rw [← abs_of_pos o,abs_mul,← Real.sqrt_sq_eq_abs σ,one,Real.sqrt_one,one_mul]
  exact h.2.2.resolve_left y.ne

theorem target {X : Type} {c d R : X → ℝ} {K : Set X}
    (w : ∀ t ∈ K, |c t| ≤ a ∧ |d t| ≤ a/1000) (t)
    (p : t ∈ Window.target (guide c d) L (2*q) R K q) :
    Mark (family (c t) (d t)) L (R t) q := by
  have n := b.launch.box (c t) (d t) (w t p.1).1 (w t p.1).2
  refine ⟨b.strip n p.2.1 p.2.2.1,?_⟩
  rw [← Shot.read _ (b.base.trans p.2.1)]
  exact p.2.2.2

end Bench

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Bench.side
#print axioms ClosedSimilarity.Limits.Ray.Bench.target

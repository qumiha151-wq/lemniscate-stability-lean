import CentroidEscape.ShortCube
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace Chord
open Metric
open scoped NNReal

/-- A fixed-point certificate from finitely many measurements and a midpoint estimate.
    The existence radius may be much smaller than the uniqueness radius. -/
theorem fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {p : ι → ℝ} {d M L r : ℝ}
    (c : Control f p d M) (hL : 0 ≤ L)
    (samples : ∀ i : ι, ‖f (p+d • Pi.single i 1)-f p‖ ≤ L*d)
    (hr : 0 ≤ r) (small : 2*r ≤ d) (q : ℝ≥0) (hq : q < 1)
    (smallSlope : Fintype.card ι * (L+20*M*d) ≤ (q:ℝ))
    (res : ‖f p-p‖+(q:ℝ)*r ≤ r) :
    ∃ x ∈ closedBall p r, f x = x ∧ ∀ y ∈ closedBall p (d/2), f y = y → y = x := by
  have k {x y : ι → ℝ} (hx : x ∈ closedBall p (d/2)) (hy : y ∈ closedBall p (d/2)) :
      ‖f x-f y‖ ≤ (q:ℝ)*‖x-y‖ := (box c hL samples (by linarith) hy hx).trans
    (mul_le_mul_of_nonneg_right smallSlope (norm_nonneg _))
  have inc : closedBall p r ⊆ closedBall p (d/2) := closedBall_subset_closedBall (by linarith)
  have hp : p ∈ closedBall p r := mem_closedBall_self hr
  have hmap : MapsTo f (closedBall p r) (closedBall p r) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    have e := k (inc hx) (inc hp)
    rw [mem_closedBall,dist_eq_norm] at hx
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f p) _).trans
      (by linarith only [e,res,mul_le_mul_of_nonneg_left hx q.coe_nonneg])
  have hcontract : ContractingWith q (hmap.restrict f _ _) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x) (f y) ≤ (q:ℝ)*dist (x : ι → ℝ) (y : ι → ℝ)
    rw [dist_eq_norm,dist_eq_norm]
    exact k (inc x.property) (inc y.property)
  obtain ⟨x,hx,fx,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hcontract hp (edist_ne_top p (f p))
  refine ⟨x,hx,fx,?_⟩
  intro y hy fy
  have a := k hy (inc hx)
  rw [fy,show f x=x from fx] at a
  have b : (q:ℝ)<1 := hq
  have z : ‖y-x‖=0 := by nlinarith only [a,b,norm_nonneg (y-x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp z)
end Chord

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Chord.fixed

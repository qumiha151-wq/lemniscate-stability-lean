import LengthGrowth.Winding.Outer

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {K : ℝ → ℝ} {P : ℝ → ℂ} {C : ℝ}
variable {r L ε : ℝ → ℝ} {Z X T : ℝ → ℝ → ℂ} {k V : ℝ → ℝ → ℝ}

/-- The probability measure from arclength on one period, tested after
division of the position by the prescribed scale r. -/
def mean (r : ℝ) (Z : ℝ → ℂ) (V : ℝ → ℝ) (f : ℂ → ℝ) : ℝ :=
  (∫ u in (0:ℝ)..4, V u * f (Z u / (r:ℂ))) / ∫ u in (0:ℝ)..4, V u

theorem re_test : Test (fun z => z.re) := by
  intro x y
  rw [← sub_re]
  exact Complex.abs_re_le_norm _

theorem im_test : Test (fun z => z.im) := by
  intro x y
  rw [← sub_im]
  exact Complex.abs_im_le_norm _

/-- Data for an entire time family. No evolution equation is required. -/
structure Family (K : ℝ → ℝ) (P : ℝ → ℂ) (C : ℝ)
    (r L ε : ℝ → ℝ) (Z X T : ℝ → ℝ → ℂ) (k V : ℝ → ℝ → ℝ) : Prop where
  model : RoundEnd K P C
  cont : Continuous K
  high : 41/40 < ‖P (5/4)‖
  arc : ∀ t : ℝ, 0 ≤ t → Approximation K P C (L t) (ε t) (k t) (X t) (T t)
  images : ∀ t : ℝ, 0 ≤ t → ImageData (r t) (X t) (Z t)
  measure : ∀ t : ℝ, 0 ≤ t → ∀ f, Test f →
    mean (r t) (Z t) (V t) f = ∫ z in (0:ℝ)..1, reflect f (X t z)
  long : Tendsto L atTop atTop
  small : Tendsto (fun t => L t * ε t) atTop (𝓝 0)
  smaller : Tendsto (fun t => L t^2 * ε t) atTop (𝓝 0)

namespace Family
variable (a : Family K P C r L ε Z X T k V)
include a

theorem centre (t : ℝ) (ht : 0 ≤ t) :
    (0:ℂ) ∈ range (Z t) ∧
    mean (r t) (Z t) (V t) (fun w => w.re) = 0 ∧
    mean (r t) (Z t) (V t) (fun w => w.im) = 0 := by
  refine ⟨(a.images t ht).at_origin (a.arc t ht).start,?_⟩
  rw [a.measure t ht _ re_test,a.measure t ht _ im_test,reflect_re,reflect_im]
  simp

theorem diameter :
    ∃ m : ℝ, 41/20 < m ∧
      Tendsto (fun t => Metric.diam (range (Z t)) / r t) atTop (𝓝 m) := by
  obtain ⟨s,hs⟩ := a.model.peak a.high
  let m := 2*‖P s‖
  refine ⟨m,by unfold m; linarith only [hs.above],?_⟩
  have hb : Tendsto (fun t => 2*(L t*ε t*(C+1))) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (a.small.mul_const (C+1)).const_mul 2
  have hd : ∀ᶠ t in atTop, |Metric.diam (range (Z t)) / r t - m| ≤
      2*(L t*ε t*(C+1)) := by
    filter_upwards [eventually_ge_atTop (0:ℝ),a.long.eventually (eventually_ge_atTop s)]
      with t ht hl
    exact (a.images t ht).diameter (a.arc t ht) hs hl
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hd hb

theorem lower {t : ℝ} (ht : 0 ≤ t) (hl : 1 ≤ L t) :
    1/2 ≤ L t * mean (r t) (Z t) (V t) defect := by
  rw [a.measure t ht _ defect_test,reflect_defect]
  exact (a.arc t ht).toArc.lower hl

theorem defect_limit : Tendsto (fun t => L t * mean (r t) (Z t) (V t) defect)
    atTop (𝓝 (defect_total P)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (loss_limit C a.long a.smaller)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.dist_eq,a.measure t ht _ defect_test,reflect_defect]
  exact (a.arc t ht).defect_error a.cont

theorem deficit : 1/2 ≤ defect_total P := by
  apply ge_of_tendsto a.defect_limit
  filter_upwards [eventually_ge_atTop (0:ℝ),a.long.eventually (eventually_ge_atTop 1)]
    with t ht hl
  exact a.lower ht hl

end Family

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Family.centre
#print axioms LengthGrowth.Winding.Family.diameter
#print axioms LengthGrowth.Winding.Family.defect_limit
#print axioms LengthGrowth.Winding.Family.deficit

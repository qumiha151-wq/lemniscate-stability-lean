import SolitonClassification.Reflection.OrderedValues

/-! # Monotone limiting stress throughout the first reflected half -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

def baseline (t s : ℝ) := width t (quarterMass t*s)

theorem anomaly_mono {t : ℝ} (d : 0<t) : StrictMono (anomaly t) := by
  obtain ⟨g,e⟩ := elapsed_iso d
  rw [order e]
  exact g.symm.strictMono

theorem weight_form (t x : ℝ) : weight t x=1-(1-t^2)*sin x^2 := by
  rw [weight,weight_sq]
  linear_combination sin_sq_add_cos_sq x

variable {t : ℝ} (i : t∈Ioo (0:ℝ) 1)
include i

theorem baseline_anti : AntitoneOn (baseline t) (Icc 0 1) := by
  intro x l y r e
  have d := quarterMass_pos t
  let u s := anomaly t (quarterMass t*s)
  have f : Monotone u := fun _ _ h =>
    (anomaly_mono i.1).monotone (mul_le_mul_of_nonneg_left h d.le)
  have g := f l.1
  have k := f r.2
  have b := f e
  rw [show u 0=0 by simp [u,anomaly_zero i.1]] at g
  rw [show u 1=π/2 by simp [u,anomaly_quarter i.1]] at k
  have s := sin_le_sin_of_le_of_le_pi_div_two (le_trans (by linarith [pi_pos]) g) k b
  have a := sin_nonneg_of_nonneg_of_le_pi g (by linarith [pi_pos])
  change weight t (u y)≤weight t (u x)
  rw [weight_form,weight_form]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a s 2)
    (sub_nonneg.mpr (pow_le_one₀ i.1.le i.2.le))) _

theorem baseline_zero : baseline t 0=1 := by
  simp [baseline,width,weight,mul_zero,anomaly_zero i.1,weight_sq]

theorem baseline_one : baseline t 1=t^2 := by
  simp [baseline,width,weight,anomaly_quarter i.1,weight_sq]

theorem baseline_range {s : ℝ} (a : s∈Icc (0:ℝ) 1) :
    t^2≤baseline t s ∧ baseline t s≤1 := by
  refine ⟨?_,?_⟩
  · simpa only [baseline_one i] using
      baseline_anti i a (right_mem_Icc.mpr zero_le_one) a.2
  simpa only [baseline_zero i] using
    baseline_anti i (left_mem_Icc.mpr zero_le_one) a a.1

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.baseline_anti
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.baseline_range

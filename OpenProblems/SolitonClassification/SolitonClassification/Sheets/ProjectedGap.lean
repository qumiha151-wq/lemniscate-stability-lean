import SolitonClassification.Sheets.AnalyticOpening

/-! # Pass from state-space splitting to an actual planar gap in the moving stress direction -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
structure Opening (θ : ℝ) (z : Frame) (c : ℕ → ℝ) (x y : ℕ → Frame) : Prop where
  gap : ∃ v : ℂ, (spin (-z.2)*v).re=coefficient θ z ∧
    Tendsto (fun n => c n^2 • (draw (x n)-draw (y n))) atTop (𝓝 v)
  rotated : ∀ {a : ℕ → ℝ}, Tendsto a atTop (𝓝 z.2) →
    Tendsto (fun n => c n^2*(spin (-a n)*(draw (x n)-draw (y n))).re)
      atTop (𝓝 (coefficient θ z))

theorem Windows.opening {θ : ℝ} {z : Frame} {J K : Window} (w : Windows θ z J K)
    {x y : ℕ → Frame} {c : ℕ → ℝ} (h : Tendsto x atTop (𝓝 z)) (t : Tendsto y atTop (𝓝 z))
    (r : Tendsto (fun n => c n^2 • (x n-y n)) atTop (𝓝 (localDifference J K z))) :
    Opening θ z c x y := by
  let v := fderiv ℝ draw z (localDifference J K z)
  have i := secant ((draw_smooth w.height).hasStrictFDerivAt (by simp)) h t r
  have d := secant ((along_smooth z.2 w.height).hasStrictFDerivAt (by simp)) h t r
  rw [w.projection] at d
  have q {a : ℕ → ℝ} (l : Tendsto a atTop (𝓝 z.2)) :
      Tendsto (fun n => c n^2*(spin (-a n)*(draw (x n)-draw (y n))).re)
        atTop (𝓝 (spin (-z.2)*v).re) := by
    have j := (Complex.continuous_re.tendsto _).comp
      (((spin_c.tendsto _).comp l.neg).mul i)
    apply j.congr
    intro n
    simp only [Function.comp_apply,Complex.real_smul]
    rw [mul_left_comm,Complex.re_ofReal_mul]
  have j : (spin (-z.2)*v).re=coefficient θ z := by
    apply tendsto_nhds_unique (q (tendsto_const_nhds (x:=z.2)))
    simpa only [along_eq,mul_sub,Complex.sub_re,smul_eq_mul] using d
  exact ⟨⟨v,j,i⟩,fun l => j ▸ q l⟩
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Windows.opening

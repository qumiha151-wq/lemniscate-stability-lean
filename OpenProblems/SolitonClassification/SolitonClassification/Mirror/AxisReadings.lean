import SolitonClassification.Mirror.BodyReading

/-! # Limit of the three measurements along any sequence of positive marks -/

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

theorem measure_limit {p : ℕ → Profile} {Y W : ℝ → ℂ}
    (a : Convergence (fun n => (p n).slow) Y W) (e : Ellipse Y W)
    {σ : ℝ} (h : Ellipse.Signed Y W σ) (j : ratio Y=target)
    {u x : ℕ → ℝ} {s : ℝ} (l : Tendsto u atTop (𝓝 s))
    (v : ∀ n, measures (p n) (x n)=measures (p n) (u n))
    (b : ∀ n, Origin (p n) (x n)) :
    ∃ t, Axis t ∧ Tendsto (fun n => measures (p n) (x n)) atTop
      (𝓝 (0,σ*t,level t)) := by
  have q := (reading_limit a e h l).congr (fun n => (v n).symm)
  have z : Selected.x (ratio Y) (Ellipse.polar Y W s)=0 := by
    apply tendsto_nhds_unique q.fst_nhds
    exact tendsto_const_nhds.congr fun n => by
      change 0=(p n).along (x n)/_
      rw [(b n).along,zero_div]
  have m : ‖W s‖=ovalWeight (ratio Y) (angleFrom W 0 s)^2 := by
    rw [←e.weight,radius,Real.sq_sqrt (norm_nonneg _)]
  rw [z,m,Ellipse.polar,j] at q
  rw [Ellipse.polar,j] at z
  have := D_pos
  rcases axis_on_oval high z with ⟨w,y⟩|⟨w,y⟩
  · refine ⟨target,high,?_⟩
    rw [level_high,←w]
    rw [y,show -(σ*(-D*target))/D=σ*target by field_simp] at q
    exact q
  refine ⟨target⁻¹,low,?_⟩
  rw [level_low,←w]
  rw [y,show -(σ*(-D*target⁻¹))/D=σ*target⁻¹ by field_simp] at q
  exact q

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.measure_limit

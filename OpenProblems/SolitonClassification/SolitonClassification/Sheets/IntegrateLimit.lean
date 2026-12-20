import SolitonClassification.Sheets.LaneLimits

/-! # Recover displacement limits from derivative limits on every compact interval -/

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

namespace LocalArc

theorem derivative_error {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (d : ∀ᶠ n in atTop, Differentiable ℝ (F n)) (k : Differentiable ℝ G)
    (c : Continuous (deriv G))
    (h : ∀ t : ℝ, Tendsto (fun x => deriv (F x.1) x.2) (focus t) (𝓝 (deriv G t)))
    (t : ℝ) :
    Tendsto (fun x => (F x.1 x.2-G x.2)-(F x.1 0-G 0)) (focus t) (𝓝 0) := by
  let R := |t|+1
  have p : 0<R := by unfold R;positivity
  have y : t∈Ioo (-R) R := by
    unfold R
    exact ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  have a := (show Tendsto Prod.snd (focus t) (𝓝 t) from tendsto_snd).eventually
    (Icc_mem_nhds y.1 y.2)
  apply Metric.tendsto_nhds.mpr
  intro ε i
  have e : ∀ᶠ n in atTop, ∀ x∈Icc (-R) R, |deriv (F n) x-deriv G x|≤ε/2/R := by
    apply compact_event isCompact_Icc
    intro x _
    have r := ((h x).sub ((c.tendsto x).comp tendsto_snd)).abs
    rw [sub_self,abs_zero] at r
    exact r.eventually_le_const (by positivity)
  have w := (show Tendsto Prod.fst (focus t) atTop from tendsto_fst)
  filter_upwards [w.eventually (d.and e),a] with x g b
  obtain ⟨u,v⟩ := g
  obtain ⟨s,j,z⟩ := rate_point (u.sub k) (convex_Icc (-R) R)
    (show (0:ℝ)∈Icc (-R) R from ⟨by linarith,p.le⟩) b
  rw [((u s).hasDerivAt.sub (k s).hasDerivAt).deriv] at z
  rw [Real.dist_eq,sub_zero]
  change |(F x.1-G) x.2-(F x.1-G) 0| < ε
  rw [←rate_mul,sub_zero,abs_mul,z]
  exact lt_of_le_of_lt (mul_le_mul (v _ j) (abs_le.mpr b) (abs_nonneg _)
    (by positivity)) (by rw [div_mul_cancel₀ _ p.ne'];exact half_lt_self i)

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.derivative_error

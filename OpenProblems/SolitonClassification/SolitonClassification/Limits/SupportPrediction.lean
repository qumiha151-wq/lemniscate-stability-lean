import SolitonClassification.Limits.SupportMoments
import SolitonClassification.Limits.MeasuredEllipse

/-! # Five measured errors and an alternative for the angle of a support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Profile
variable (p : Profile)

def circuitsOn (u : ℝ) := |p.totalTurn u|/(2*π)
def predictedCount (u : ℝ) := 2*p.circuitsOn u*(1+p.minimumStress)*kappaStar

structure SupportMatch (u ε : ℝ) : Prop where
  length : |u-p.circuitsOn u/omega0*ovalMoment p.observedRatio 1|<ε
  energy : |p.arcBending 0 u/p.A^3-γ*(p.circuitsOn u/omega0*ovalMoment p.observedRatio 3)|<ε
  changes : |p.inflections 0 u-p.predictedCount u|<ε
  allZeros : |p.distinct 0 u-p.predictedCount u|<ε
  absolute : |p.absolute 0 u-π*p.predictedCount u|<ε
  angle : 1-ε<p.minimumStress ∨ ∃ k : ℕ, 1≤k ∧ |(|p.totalTurn u|)-k*π|<ε

end Profile

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem support_match {u : ℕ → ℝ} {L ε : ℝ}
    (e : Ellipse Y W) (l : Tendsto u atTop (𝓝 L))
    (h : ∀ n, (p n).SupportLap (u n)) (z : ∀ n x, 0<(p n).slow.w x)
    (i : 0<ε) : ∀ᶠ n in atTop, (p n).SupportMatch (u n) ε := by
  obtain ⟨c,j,r,b⟩ := a.rotated_limits e l h z
  let q := angleFrom W 0 L/(2*π)
  have t := a.minimum_support_limit e l h
  have v : Tendsto (fun n => (p n).observedRatio) atTop (𝓝 (ratio Y)) := by
    simpa only [Profile.observedRatio,Real.sqrt_sq e.ratio_bounds.1.le] using t.sqrt
  have w := moment_continuity v (fun n => (p n).observed_range)
  have k : Tendsto (fun n => (p n).circuitsOn (u n)/omega0*ovalMoment (p n).observedRatio 1)
      atTop (𝓝 L) := by
    rw [j]
    exact (c.div_const omega0).mul (w 1)
  have g : Tendsto (fun n => (p n).predictedCount (u n)) atTop
      (𝓝 (2*q*(1+ratio Y^2)*kappaStar)) :=
    ((c.const_mul 2).mul (t.const_add 1)).mul_const kappaStar
  have d : ∀ᶠ n in atTop, 1-ε<(p n).minimumStress ∨
      ∃ k : ℕ, 1≤k ∧ |(|(p n).totalTurn (u n)|)-k*π|<ε := by
    rcases a.support_class e l h with m|⟨k,o,f⟩
    · rw [m,one_pow] at t
      exact (t.eventually_const_lt (by linarith : 1-ε<1)).mono fun n a => .inl a
    have m := c.mul_const (2*π)
    simp only [f,div_mul_cancel₀ _ (by positivity : 2*π≠0)] at m
    exact (difference_small i m tendsto_const_nhds).mono fun n a => .inr ⟨k,o,a⟩
  filter_upwards [difference_small i l k,
    difference_small i b (((c.div_const omega0).mul (w 3)).const_mul γ),
    difference_small i r.changes g,difference_small i r.zeros g,
    difference_small i r.absolute (g.const_mul π),d] with n a₁ a₂ a₃ a₄ a₅ a₆
  exact ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.support_match

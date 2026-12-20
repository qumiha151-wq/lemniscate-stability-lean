import SolitonClassification.Reflection.ScaledPosition

/-! # Normalizing by the observed peak of the closed profile -/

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

namespace Oval

open Axes
variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem relation : ∀ᶠ j in atTop, (X j).X=(P j).curve := by
  filter_upwards [s.closed] with j c
  obtain ⟨h,e⟩ := c
  rw [e]
  exact (P j).profile_X h.2.1 h.closes

theorem measured : Tendsto (fun j => (X j).H/(P j).R^2) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε i
  filter_upwards [s.closed,s.toSequence.peak_limit i] with j c p
  obtain ⟨h,e⟩ := c
  rw [e,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (p h).1)]
  linarith [(p h).2]

theorem true_scale : Tendsto (fun j => (P j).R/(X j).A) atTop (𝓝 1) := by
  have h := (measured s).sqrt.inv₀ (by simp)
  rw [Real.sqrt_one,inv_one] at h
  apply h.congr'
  filter_upwards with j
  rw [Real.sqrt_div (X j).Hp.le,Real.sqrt_sq (P j).Rp.le,inv_div]
  rfl

theorem rotation_limit : Tendsto (fun j => (P j).turn) atTop (𝓝 π) := by
  obtain ⟨Z,t,u⟩ := s.paths
  have k := t (right_mem_Icc.mpr zero_le_one)
  rw [reference,mul_one,orbit_quarter s.ratio.1] at k
  have v : Tendsto (fun j : ℕ => slice Z j 1) atTop (𝓝 (far a)) := by
    rw [←k]
    exact (Z.continuous.tendsto _).comp
      (ENat.tendsto_natCast_nhds_top.prodMk_nhds tendsto_const_nhds)
  have w := v.snd_nhds.fst_nhds.snd_nhds.const_mul 2
  rw [show 2*(far a).2.1.2=π by rw [far];dsimp;ring] at w
  exact w.congr' (u.mono fun _ e => congrArg rotation e.symm)

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.relation
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.true_scale
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.rotation_limit

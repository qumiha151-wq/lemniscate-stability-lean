import SolitonClassification.Limits.RadiusSum

/-! # Accumulation is confined to simultaneous zeros -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem finite_meeting (l : s≤t) (v : ∀ x∈Icc s t, 0<reach Y W x) :
    (meeting Y W s t).Finite := by
  obtain ⟨x,i,j⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l)
    a.reach_lipschitz.continuous.continuousOn
  apply (a.finite_above (v x i) l).subset
  intro c h
  obtain ⟨u,m,n⟩ := h
  let y := max s (leftEnd W c)
  have e : y∈Icc s t := ⟨le_max_left _ _,max_le l n⟩
  have g : y∈Icc (leftEnd W c) (rightEnd W c) :=
    ⟨le_max_right _ _,max_le m ((inside u).1.trans (inside u).2).le⟩
  exact ⟨⟨u,m,n⟩,(show reach Y W x≤reach Y W y from j e).trans_eq (a.reach_eq u g)⟩

theorem accumulating {u : ℕ → ℝ} (m : ∀ n, u n∈centers Y W)
    (j : Function.Injective u) (k : Tendsto u atTop (𝓝 t)) :
    Y t=0 ∧ W t=0 ∧ Tendsto (fun n => amplitude W (u n)) atTop (𝓝 0) := by
  have d := k.dist (k.comp (tendsto_add_atTop_nat 1))
  rw [dist_self] at d
  have e : Tendsto (fun n => halfSpan W (u n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (positive (m n)).le) _ d
    intro n
    exact (le_add_of_nonneg_right (positive (m (n+1))).le).trans
      (a.separate (m n) (m (n+1)) (j.ne (by omega)))
  have l := e.const_mul γ
  rw [mul_zero] at l
  have r := tendsto_nhds_unique (a.reach_lipschitz.continuous.continuousAt.tendsto.comp k)
    (l.congr (fun n => (reach_center (m n)).symm))
  exact ⟨((reach_zero_iff Y W t).mp r).1,((reach_zero_iff Y W t).mp r).2,l⟩

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.finite_meeting
#print axioms ClosedSimilarity.Limits.Chain.accumulating

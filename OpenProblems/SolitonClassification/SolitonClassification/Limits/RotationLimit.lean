import SolitonClassification.Limits.SupportRotation
import SolitonClassification.Limits.SupportLimit

/-! # The stress maximum determines the returning frame without another subsequence -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem multiplier_limit {u : ℕ → ℝ} {L : ℝ}
    (h : ∀ n, (p n).SupportLap (u n)) (l : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n => (p n).multiplier (u n)) atTop (𝓝 (W L/W 0)) := by
  have j : W 0≠0 := norm_pos_iff.mp (Profile.trace a).peak_pos
  have v : Tendsto (fun n => (p n).slow.W (u n)) atTop (𝓝 (W L)) :=
    by simpa only [Function.comp_def,id_eq] using (a.stress L).comp (tendsto_id.prodMk l)
  refine (v.div (a.value 0) j).congr ?_
  intro n
  have k : (p n).slow.W 0≠0 := norm_ne_zero_iff.mp (by
    change (p n).slow.w 0≠0
    rw [(p n).slow_peak];exact one_ne_zero)
  rw [Pi.div_apply,div_eq_iff k]
  simpa only [zero_add] using ((p n).returns (h n)).wp 0

theorem support_returns {u : ℕ → ℝ} {L : ℝ}
    (h : ∀ n, (p n).SupportLap (u n)) (l : Tendsto u atTop (𝓝 L)) (i : 0<L) :
    Returns Y W L (W L/W 0) := by
  have r := a.multiplier_limit h l
  have e : ‖W L/W 0‖=1 := tendsto_nhds_unique r.norm
    (tendsto_const_nhds.congr fun n => ((p n).multiplier_unit (u n)).symm)
  refine ⟨i,e,fun x => ?_,fun x => ?_⟩
  · have v := (a.pos (x+L)).comp (tendsto_id.prodMk (l.const_add x))
    simp only [Function.comp_def,id_eq] at v
    exact tendsto_nhds_unique v ((r.mul (a.point x)).congr fun n =>
      (((p n).returns (h n)).yp x).symm)
  have v := (a.stress (x+L)).comp (tendsto_id.prodMk (l.const_add x))
  simp only [Function.comp_def,id_eq] at v
  exact tendsto_nhds_unique v ((r.mul (a.value x)).congr fun n =>
    (((p n).returns (h n)).wp x).symm)

theorem support_parity {u : ℕ → ℝ} {L : ℝ} (e : Y 0=0)
    (h : ∀ n, (p n).SupportLap (u n)) (l : Tendsto u atTop (𝓝 L))
    (v : ∀ x∈Icc 0 L, 0<reach Y W x) :
    0<L ∧ ∃ z : (visits Y W 0 L).Finite,
      Tendsto (fun n => (p n).multiplier (u n)) atTop (𝓝 ((-1:ℂ)^(visits Y W 0 L).ncard)) ∧
      Returns Y W L ((-1:ℂ)^(visits Y W 0 L).ncard) ∧
      variationOnFromTo (reach Y W) univ 0 L = D*∑ x∈z.toFinset, jump Y W x := by
  have k : Chain Y W := ⟨Profile.full_trace a,e⟩
  have i := a.positive_period e l (fun n => (h n).positive) (fun n => (p n).w_period (h n))
  have j := a.support_returns h l i
  obtain ⟨z,m,g⟩ := k.cycle_rule j v
  refine ⟨i,z,?_,?_,g⟩
  · rw [←m];exact a.multiplier_limit h l
  rw [←m];exact j

theorem closed_even {L : ℝ} (e : Y 0=0)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) (v : residual Y W=∅) :
    ∃ z : (visits Y W 0 L).Finite,
      Even (visits Y W 0 L).ncard ∧
      variationOnFromTo (reach Y W) univ 0 L = D*∑ x∈z.toFinset, jump Y W x :=
  (show Chain Y W from ⟨Profile.full_trace a,e⟩).closed_parity (Profile.closed_trace a l) v

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.multiplier_limit
#print axioms ClosedSimilarity.Limits.Convergence.support_parity
#print axioms ClosedSimilarity.Limits.Convergence.closed_even

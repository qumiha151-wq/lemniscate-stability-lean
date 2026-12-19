import SolitonClassification.Limits.BranchClock

/-! # Use the small signed turn itself as a local analytic coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

theorem invert_angle {q : ℝ} {z : ℝ → Box} (h : q^2=3*γ)
    (a : AnalyticAt ℝ z 0) (i : z 0=base q) :
    ∃ e : ℝ → ℝ, AnalyticAt ℝ e 0 ∧ e 0=0 ∧
      (∀ᶠ t in 𝓝 0, angle (e t) (z (e t))=t) ∧
      (∀ᶠ u in 𝓝 (0:ℝ), e (angle u (z u))=u) ∧
      (∀ᶠ t in 𝓝 0, t*q<0 → 0<e t) := by
  let F (p : ℝ × ℝ) := angle p.2 (z p.2)-p.1
  have b : AnalyticAt ℝ F (0,0) := by
    have d := (angle_analytic a).contDiffAt (n:=ω)
    exact ((d.comp (0,0) contDiffAt_snd).sub contDiffAt_fst).analyticAt
  have n : cycle*(-q/3)≠0 := mul_ne_zero cycle_pos.ne' (by nlinarith [γ_pos])
  have v : HasDerivAt (fun u => F (0,u)) (cycle*(-q/3)) 0 := (angle_d a i).sub_const _
  obtain ⟨e,c,r,k,l⟩ := scalar_graph b (by simp [F,angle]) v n
  have j : ∀ᶠ t in 𝓝 0, angle (e t) (z (e t))=t :=
    k.mono fun t w => sub_eq_zero.mp w
  refine ⟨e,c,r,j,?_,?_⟩
  · have m : Tendsto (fun u => angle u (z u)) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,angle,zero_mul] using (angle_analytic a).continuousAt
    filter_upwards [(m.prodMk_nhds tendsto_id).eventually l] with u w
    exact w.mp (sub_self _)
  have v : Tendsto (fun t => cycle*avg (spinRate (z (e t)))*q) (𝓝 0)
      (𝓝 (cycle*(-q/3)*q)) := by
    have v := ((avg.continuous.comp spin_cd.continuous).continuousAt
      (x:=z (e 0))).comp (x:=0) ((show ContinuousAt z (e 0) by rw [r];exact a.continuousAt).comp c.continuousAt)
    simpa only [Function.comp_def,r,i,avg_spin,ContinuousAt] using
      ((v.tendsto.const_mul cycle).mul_const q)
  have n : cycle*(-q/3)*q<0 := by
    rw [mul_assoc]
    exact mul_neg_of_pos_of_neg cycle_pos (by nlinarith [γ_pos])
  filter_upwards [v.eventually_lt_const n,j] with t o b
  intro s
  by_contra! d
  have u := mul_nonneg_of_nonpos_of_nonpos d o.le
  rw [←mul_assoc,←angle,b] at u
  exact s.not_ge u

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.invert_angle

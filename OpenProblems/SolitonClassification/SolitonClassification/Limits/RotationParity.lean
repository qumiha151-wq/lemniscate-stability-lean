import SolitonClassification.Limits.VisitSum
import SolitonClassification.Limits.PassingPeriods

/-! # The parity rule for a chain returning up to rotation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

structure Returns (Y W : ℝ → ℂ) (L : ℝ) (r : ℂ) : Prop where
  positive : 0<L
  unit : ‖r‖=1
  yp : ∀ t, Y (t+L)=r*Y t
  wp : ∀ t, W (t+L)=r*W t

theorem ClosedTrace.returns {Y W : ℝ → ℂ} {L : ℝ} (g : ClosedTrace Y W L) :
    Returns Y W L 1 :=
  ⟨g.positive,norm_one,fun t => by rw [g.yp t,one_mul],fun t => by rw [g.wp t,one_mul]⟩

theorem Returns.repeat_radius {Y W : ℝ → ℂ} {L : ℝ} {r : ℂ} (g : Returns Y W L r) :
    Function.Periodic (radius W) L := by
  intro t
  simp only [radius,g.wp t,norm_mul,g.unit,one_mul]

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem cycle_rule {L : ℝ} {r : ℂ} (g : Returns Y W L r)
    (v : ∀ x∈Icc 0 L, 0<reach Y W x) :
    ∃ z : (visits Y W 0 L).Finite,
      r=(-1:ℂ)^(visits Y W 0 L).ncard ∧
      variationOnFromTo (reach Y W) univ 0 L = D*∑ x∈z.toFinset, jump Y W x := by
  have h : Y L=0 := by simpa only [zero_add,a.origin,mul_zero] using g.yp 0
  have k : W L=r*W 0 := by simpa only [zero_add] using g.wp 0
  have i : ‖W L‖=1 := by rw [k,norm_mul,g.unit,a.peak,one_mul]
  obtain ⟨z,w,m⟩ := a.visit_sum a.center (show L∈centers Y W from
    ⟨h,by rw [i];norm_num⟩) g.positive v
  refine ⟨z,?_,m⟩
  rw [axis,axis,i,a.peak,Complex.ofReal_one,div_one,div_one,k] at w
  exact mul_right_cancel₀ (norm_pos_iff.mp a.peak_pos) w

theorem closed_parity {L : ℝ} (g : ClosedTrace Y W L)
    (e : residual Y W=∅) :
    ∃ z : (visits Y W 0 L).Finite,
      Even (visits Y W 0 L).ncard ∧
      variationOnFromTo (reach Y W) univ 0 L = D*∑ x∈z.toFinset, jump Y W x := by
  have v (x : ℝ) (_ : x∈Icc 0 L) : 0<reach Y W x := by
    rw [reach_pos]
    by_contra! w
    exact (show x∉residual Y W by simp [e]) w
  obtain ⟨z,k,u⟩ := a.cycle_rule g.returns v
  exact ⟨z,(neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℂ)≠1)).mp k.symm,u⟩

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.cycle_rule
#print axioms ClosedSimilarity.Limits.Chain.closed_parity

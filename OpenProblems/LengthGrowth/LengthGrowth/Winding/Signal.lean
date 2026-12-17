import LengthGrowth.Winding.Cone
import LengthGrowth.Winding.Oscillation

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {K : ℝ → ℝ} {P : ℝ → ℂ} {C : ℝ}
variable {r L ε : ℝ → ℝ} {Z X T : ℝ → ℝ → ℂ} {k V : ℝ → ℝ → ℝ}


/-- A single Lipschitz observable, zero on the unit disk, detects a
nonvanishing oscillation exactly at first order. -/
def Signal (r L : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ) : Prop :=
  ∃ b δ : ℝ, 1 < b ∧ 0 < δ ∧ Test (outside b) ∧ uniform (outside b) = 0 ∧
    (∃ᶠ t in atTop, mean (r t) (Z t) (V t) (outside b) = 0) ∧
    (∃ᶠ t in atTop, δ ≤ L t * mean (r t) (Z t) (V t) (outside b)) ∧
    ∀ c : ℝ, ¬ Tendsto (fun t => L t * mean (r t) (Z t) (V t) (outside b)) atTop (𝓝 c)

theorem Family.signal (g : Family K P C r L ε Z X T k V)
    (copy : ∀ t, 0 ≤ t → Horizontal (r t) (X t) (Z t)) (ho : Oscillation r Z) :
    Signal r L Z V := by
  obtain ⟨b,d,hb,hd,lo,hi⟩ := ho
  let δ := (d-b)^2/2
  have hδ : 0 < δ := by
    have u := sub_pos.mpr hd
    unfold δ
    positivity
  have he (t : ℝ) (ht : 0 ≤ t) :
      mean (r t) (Z t) (V t) (outside b) = ∫ u in (0:ℝ)..1, outside b (X t u) := by
    rw [g.measure t ht _ (outside_test b),outside_reflected]
  have low : ∃ᶠ t in atTop, mean (r t) (Z t) (V t) (outside b) = 0 := by
    apply (lo.and_eventually (eventually_ge_atTop (0:ℝ))).mono
    rintro t ⟨hh,ht⟩
    rw [he t ht]
    have e : (∫ z in (0:ℝ)..1, outside b (X t z)) = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le zero_le_one] at hz
      obtain ⟨u,hu⟩ := (copy t ht).attained z hz
      exact max_eq_right (sub_nonpos.mpr (hu ▸ hh u))
    simp [e]
  have high : ∃ᶠ t in atTop, δ ≤ L t * mean (r t) (Z t) (V t) (outside b) := by
    apply (hi.and_eventually (eventually_ge_atTop (0:ℝ))).mono
    rintro t ⟨⟨u,hu⟩,ht⟩
    obtain ⟨z,hz,hz'⟩ := (copy t ht).all u
    rw [he t ht]
    refine le_trans ?_ ((g.arc t ht).toArc.cone (outside_test b) (fun _ => le_max_right _ _)
      (by simp [outside,show 0 ≤ b by linarith]) hz)
    have e : d-b ≤ outside b (X t z) :=
      (sub_le_sub_right (hu.trans_eq hz') b).trans (le_max_left _ _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hd.le) e 2) (by norm_num)
  refine ⟨b,δ,hb,hδ,outside_test b,outside_uniform hb.le,low,high,?_⟩
  intro c h
  rcases lt_or_ge c δ with hc|hc
  · obtain ⟨t,h₁,h₂⟩ := (high.and_eventually ((tendsto_order.mp h).2 δ hc)).exists
    exact (not_lt.mpr h₁) h₂
  obtain ⟨t,h₁,h₂⟩ := (low.and_eventually ((tendsto_order.mp h).1 0 (hδ.trans_le hc))).exists
  simp [h₁] at h₂

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.Family.signal

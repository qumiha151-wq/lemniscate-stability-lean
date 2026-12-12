import LengthGrowth.ActualFlow.JoinLead
import LengthGrowth.ActualFlow.JoinLeibniz

/-! Reading the two abstract time-space actions in physical coordinates. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

theorem diff_action {V : Submodule ℂ Jet} (A : V →L[ℂ] H) (p : Time V) (q : Time H) :
    ∀ᵐ t ∂half, ⇑(diff A p q t) =ᵐ[half] fun x => q t x - A (p t) x := by
  unfold diff
  filter_upwards [Lp.coeFn_sub (restrictTime q) (restrictTime (A.compLp p)), restrictTime_ae q,
    restrictTime_ae (A.compLp p), ae_restrict_of_ae (A.coeFn_compLp p)] with t ht hq hp ha
  rw [ht, Pi.sub_apply, hq, hp, ha]
  exact Lp.coeFn_sub _ _

private theorem base_action (j : Jet) :
    ⇑(-j 4 - (5/2:ℂ) • j 2 - (2:ℂ) • j 0) =ᵐ[half]
      fun x => applyJet 0 (fun i => j i x) := by
  filter_upwards [Lp.coeFn_sub (-j 4 - (5/2:ℂ) • j 2) ((2:ℂ) • j 0),
    Lp.coeFn_sub (-j 4) ((5/2:ℂ) • j 2), Lp.coeFn_neg (j 4),
    Lp.coeFn_smul (5/2:ℂ) (j 2), Lp.coeFn_smul (2:ℂ) (j 0)] with x h₁ h₂ h₃ h₄ h₅
  simp only [h₁, Pi.sub_apply, h₂, h₃, Pi.neg_apply, h₄, h₅, Pi.smul_apply, smul_eq_mul,
    applyJet, Complex.ofReal_zero, zero_mul, add_zero]

theorem far_action (w : ℝ) (j : D) :
    ⇑(farL w j) =ᵐ[half] fun x => applyJet (-w) (fun i => j.val i x) := by
  let z := -j.val 4 - (5/2:ℂ) • j.val 2 - (2:ℂ) • j.val 0
  change ⇑(z - (w:ℂ) • j.val 1) =ᵐ[half] _
  have h : ⇑z =ᵐ[half] fun x => applyJet 0 (fun i => j.val i x) := base_action j.val
  filter_upwards [Lp.coeFn_sub z ((w:ℂ) • j.val 1), h, Lp.coeFn_smul (w:ℂ) (j.val 1)]
    with x hs hz hw
  rw [hs, Pi.sub_apply, hz, hw, Pi.smul_apply, smul_eq_mul]
  simp [applyJet, sub_eq_add_neg]

theorem left_action (K : D →L[ℂ] H) (w : ℝ) (p : Time D) (q : Time H) :
    ∀ᵐ t ∂half, ⇑(diff (farL w + K) p q t) =ᵐ[half] fun x =>
      q t x - (applyJet (-w) (fun i => (p t).val i x) + K (p t) x) := by
  filter_upwards [diff_action (farL w + K) p q] with t ht
  filter_upwards [ht, Lp.coeFn_add (farL w (p t)) (K (p t)), far_action w (p t)] with x hx hs hf
  rw [hx, add_apply, hs, Pi.add_apply, hf]

theorem right_action (u : Time Edge.E) (v : Time H) :
    ∀ᵐ t ∂half, ⇑(diff Edge.evenA u v t) =ᵐ[half] fun x =>
      v t x - applyJet 0 (fun i => (u t).val i x) := by
  filter_upwards [diff_action Edge.evenA u v] with t ht
  have h : ⇑(Edge.evenA (u t)) =ᵐ[half] fun x => applyJet 0 (fun i => (u t).val i x) :=
    base_action (u t).val
  filter_upwards [ht, h] with x hx he
  rw [hx, he]

theorem lead_action {L : ℝ → ℝ} {a w : ℝ} (R : Reflect L) (d : Cuts L a w)
    (K : D →L[ℂ] H) (p : Time D) (q : Time H) (u : Time Edge.E) (v : Time H) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < L t →
      lead R d (farL w + K) p q u v t x =
        (cutoff (L t) x : ℂ) *
          (q t x - (applyJet (-w) (fun i => (p t).val i x) + K (p t) x)) +
        (cutoff (L t) (L t-x) : ℂ) *
          (v t (L t-x) - applyJet 0 (fun i => (u t).val i (L t-x))) := by
  let g := diff (farL w + K) p q
  let h := diff Edge.evenA u v
  have hg : ∀ᵐ t ∂half, ⇑(g t) =ᵐ[half] fun x =>
      q t x - (applyJet (-w) (fun i => (p t).val i x) + K (p t) x) := left_action K w p q
  have hh : ∀ᵐ t ∂half, ⇑(h t) =ᵐ[half] fun x =>
      v t x - applyJet 0 (fun i => (u t).val i x) := right_action u v
  filter_upwards [Lp.coeFn_add (d.win.T g) (R.T (d.win.T h)), d.win.formula g, d.win.formula h,
    R.formula (d.win.T h), hg, hh] with t ht hg₁ hh₁ hr hg₂ hh₂
  filter_upwards [Lp.coeFn_add (d.win.T g t) (R.T (d.win.T h) t), hg₁, hr, hg₂,
    mirror_eventually (L t) hh₁, mirror_eventually (L t) hh₂] with x hs hx he hq hm hv
  intro hl
  change (d.win.T g + R.T (d.win.T h)) t x = _
  rw [ht, Pi.add_apply, hs, Pi.add_apply, hx, hq, he, if_pos hl, hm hl, hv hl]

#print axioms diff_action
#print axioms far_action
#print axioms left_action
#print axioms right_action
#print axioms lead_action

end LengthGrowth.RotatingFront.Rows.Join

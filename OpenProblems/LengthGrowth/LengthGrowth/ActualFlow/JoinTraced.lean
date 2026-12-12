import LengthGrowth.ActualFlow.JoinPastedTrace
import LengthGrowth.ActualFlow.JoinFields

/-! Identification of the continuous trace of the first three fields on
the whole spatial half-line, including the part extended by zero. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge

variable {L : ℝ → ℝ} {a w : ℝ}

theorem space_out (hL : ∀ t, 1 ≤ L t) (R : Reflect L) (b : Localized L domain)
    (c : Localized L evenDomain) (p : Time D) (r : Time E) (i : Fin 5) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, L t ≤ x → spaceField R b c p r i t x = 0 := by
  have h : Reads (b.T i p) (fun t x => cutJet (L t) x (piece p t x) i) := b.formula i p
  have k : Reads (c.T i r) (fun t y => cutJet (L t) y (piece r t y) i) := c.formula i r
  filter_upwards [h.add ((k.reflect R).mul ((-1:ℂ)^i.val))] with t ht
  filter_upwards [ht] with x hx
  intro hl
  have hr : 3 * L t / 4 ≤ x := by linarith [hL t]
  rw [spaceField, hx, if_neg (not_lt.mpr hl), cutJet_right (hL t) hr, Pi.zero_apply,
    mul_zero, add_zero]

theorem time_out (hL : ∀ t, 1 ≤ L t) (R : Reflect L) (d : Cuts L a w)
    (c : Localized L evenDomain) (p : Time D) (q : Time H) (r : Time E) (v : Time H) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, L t ≤ x → timeField R d c p q r v t x = 0 := by
  have k : Reads (c.T 1 r) (fun t y => cutJet (L t) y (piece r t y) 1) := c.formula 1 r
  have h := (rate_reads d p q).add (((rate_reads d r v).add (k.mul (w:ℂ))).reflect R)
  filter_upwards [h] with t ht
  filter_upwards [ht] with x hx
  intro hl
  have hr : 3 * L t / 4 ≤ x := by linarith [hL t]
  rw [timeField, hx, if_neg (not_lt.mpr hl), rate_out (hL t) w (Or.inr hr),
    cutoff_zero (hL t) hr]
  simp

theorem traced (hc : Continuous L) (hL : ∀ t, 1 ≤ L t) (R : Reflect L)
    (b : Localized L domain) (c : Localized L evenDomain)
    {p : Time D} {r : Time E} {u v : ℝ → Fin 3 → H}
    (hu : LowTrace p u) (hv : LowTrace r v) :
    ∃ U : ℝ → Fin 3 → H, Continuous U ∧
      (∀ t, ‖U t‖ ≤ 4 * bound * (‖u t‖ + ‖v t‖)) ∧
      (∀ᵐ t ∂half, ∀ i : Fin 3,
        U t i = spaceField R b c p r (Fin.castLE (by decide : 3 ≤ 5) i) t) := by
  obtain ⟨U, hU, hn, hi, ho⟩ := pasted_trace hc hL hu hv
  refine ⟨U, hU, hn, ae_all_iff.mpr fun i => ?_⟩
  let j := Fin.castLE (by decide : 3 ≤ 5) i
  filter_upwards [ae_restrict_of_ae hi, space_formula R b c p r j,
    space_out hL R b c p r j] with t ht hin hout
  apply Lp.ext
  filter_upwards [ht, hin, hout, ho t] with x hx h₁ h₂ hz
  rcases lt_or_ge x (L t) with h | h
  · exact (hx h i).trans (h₁ h).symm
  · exact (hz h i).trans (h₂ h).symm

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.space_out
#print axioms LengthGrowth.RotatingFront.Rows.Join.time_out
#print axioms LengthGrowth.RotatingFront.Rows.Join.traced


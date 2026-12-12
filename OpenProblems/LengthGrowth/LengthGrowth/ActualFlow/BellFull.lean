import LengthGrowth.ActualFlow.BellPoly
import LengthGrowth.ActualFlow.BellVary
import LengthGrowth.ActualFlow.BellQuadratic

/-! All three remainders have size at most C(1+√L)Y² in L².
Only the coefficients enter the constant. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

theorem bell_full {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L H Y : ℝ} {u r : BellVars},
      BellControl L H A Y u r → PairSq L H (C*(1+Real.sqrt L)*Y^2) u.full r.full := by
  obtain ⟨P,hP,hp⟩ := bell_poly hA
  obtain ⟨V,hV,hv⟩ := bell_vary hA
  obtain ⟨Q,hQ,hq⟩ := bell_quadratic hA
  have ha : 0 < A := zero_lt_one.trans_le hA
  refine ⟨P + 2*V + 2*Q*(A+1),by positivity,?_⟩
  intro L H Y u r h
  have d := (hv h).act h.v₂
  have e := ((hq h).times (h.p.plus (h.v.up h.pos h.small))).norm (zero_le_one.trans h.len)
  refine (((hp h).plus₂ d).plus₂ e).up₂ h.pos ?_
  have h₁ := mul_nonneg hP.le (Real.sqrt_nonneg L)
  have h₂ : 0 ≤ 2*Q*(A+1) := by positivity
  calc
    _ = (P + 2*V*(1+Real.sqrt L) + 2*Q*(A+1)*Real.sqrt L)*Y^2 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg Y)
      linarith only [h₁,h₂]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.bell_full

import SolitonClassification.Limits.EllipticCost
import SolitonClassification.Limits.CubicLaw

/-! # The same cubic estimate holds beyond the shortest elliptic period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def cubicCeiling (L : ℝ) := minEnergy*(1+allowance L^3)

theorem allowance_eq (L : ℝ) :
    allowance L*((1-γ)*(2*halfTime)) = L-minLength :=
  div_mul_cancel₀ _ allowance_pos.ne'

theorem allowance_one (L : ℝ) (h : 4*halfTime≤L) : 1≤allowance L := by
  rw [allowance,le_div_iff₀ allowance_pos,one_mul,minLength]
  linarith [cross_duration]

theorem ceiling_majorizes {L : ℝ} (h : 4*halfTime≤L) :
    2*minEnergy+3*γ*(L-4*halfTime) ≤ cubicCeiling L := by
  let b := allowance L
  have i : 1≤b := allowance_one L h
  have g : L-4*halfTime=(b-1)*((1-γ)*(2*halfTime)) := by
    unfold b
    rw [sub_mul,allowance_eq,minLength]
    linarith [cross_duration]
  have j : γ*((1-γ)*(2*halfTime)) ≤ minEnergy := by
    rw [minEnergy,show γ*((1-γ)*(2*halfTime))=2*(1-γ)*D by rw [←cross_duration];ring]
    linarith [mul_le_mul_of_nonneg_right gamma_floor D_pos.le]
  have k : 1+3*(b-1)≤b^3 := by
    linarith [mul_nonneg (sq_nonneg (b-1)) (show 0≤b+2 by linarith)]
  rw [g]
  change _≤minEnergy*(1+b^3)
  linarith [mul_le_mul_of_nonneg_left k minEnergy_pos.le,
    mul_le_mul_of_nonneg_left j (sub_nonneg.mpr i)]

theorem Convergence.cubic_all {p : ℕ → Profile} {Y W : ℝ → ℂ} {L : ℝ}
    (a : Convergence (fun n => (p n).slow) Y W)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) :
    minEnergy≤mass W L ∧ mass W L≤cubicCeiling L := by
  have g := Profile.closed_trace a l
  rcases (Profile.full_trace a).ellipse_or_chain with e|h
  · obtain ⟨i,j⟩ := g.ellipse_cost e
    exact ⟨by linarith [minEnergy_pos],j.trans (ceiling_majorizes (g.ellipse_lower e))⟩
  exact ⟨(h.cubic g).1,(h.cubic g).2.1⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.ceiling_majorizes
#print axioms ClosedSimilarity.Limits.Convergence.cubic_all

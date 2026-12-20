import LengthGrowth.TwoEnds.EvenEstimate

/-! # Inverting the even far operator including the drift -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge

variable {w η : ℝ} {z : ℂ} {K : E →L[ℂ] H}

def InvPair {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P : X →L[ℂ] H) (S : H →L[ℂ] X) : Prop :=
  P.comp S = ContinuousLinearMap.id ℂ H ∧ S.comp P = ContinuousLinearMap.id ℂ X

def farEven (w : ℝ) := evenA - (w:ℂ) • Edge.coord 1

def evenPencil (A : E →L[ℂ] H) (z : ℂ) := z • Edge.coord 0 - A

theorem drift_inverse (hz : -(1/4) ≤ z.re) (hw : |w| ≤ 1/8) :
    ∃ S : H →L[ℂ] E, InvPair (evenPencil (farEven w) z) S ∧ ‖S‖ ≤ 300 ∧
      ∀ K : E →L[ℂ] H, ∀ B : ℝ, 0 ≤ B → (∀ d, ‖K d‖ ≤ B*low d) →
        scale z * ‖K.comp S‖ ≤ 300*B := by
  obtain ⟨R,p,q,t⟩ := even_inverse hz
  have b : ‖(Edge.coord 1).comp R‖ ≤ 61/10 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro f
    have v := (even_estimates hz (R f)).1
    rw [p] at v
    exact v
  have h : ‖(w:ℂ)‖ ≤ 1/8 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨S,u,v,m⟩ := Drift.corrected_inverse (op z) (Edge.coord 1) R
    (ContinuousLinearMap.ext p) (ContinuousLinearMap.ext q) b (w:ℂ) h
  have a : evenPencil (farEven w) z = op z + (w:ℂ) • Edge.coord 1 := by
    unfold evenPencil farEven op
    abel
  rw [a]
  refine ⟨S,⟨u,v⟩,?_,?_⟩
  · have e := m E (ContinuousLinearMap.id ℂ E)
    simp only [ContinuousLinearMap.id_comp] at e
    linarith
  intro P B hb hp
  have i := scale_ge z
  have j : scale z * ‖P.comp R‖ ≤ 40*B := by
    apply scaled_op (P.comp R) (by linarith : 0 < scale z) (by positivity)
    intro f
    have k := (even_estimates hz (R f)).2.2.1
    rw [p] at k
    change scale z * ‖P (R f)‖ ≤ _
    apply (mul_le_mul_of_nonneg_left (hp _) (by linarith : 0 ≤ scale z)).trans
    linarith only [mul_le_mul_of_nonneg_left k hb]
  linarith only [j,hb,mul_le_mul_of_nonneg_left (m H P) (by linarith : 0 ≤ scale z)]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.drift_inverse

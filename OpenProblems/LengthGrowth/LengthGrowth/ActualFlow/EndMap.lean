import LengthGrowth.ActualFlow.EndSolve
import LengthGrowth.ActualFlow.EndMeas
import LengthGrowth.ActualFlow.EndWeight

/-! A radius in the exponentially weighted trace norm suffices for
the whole length equation. The permitted radius is of order R^(-1/2). -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


def endCost (ω η : ℝ) := (3 + ω/(η/2))/(η/2)

def endRadius (D ω η : ℝ) := min 1 (1/(8*D*endCost ω η))

theorem endRadius_pos {D ω η : ℝ} (hD : 0 < D) (hw : 0 < ω) (hη : 0 < η) :
    0 < endRadius D ω η := by unfold endRadius endCost; positivity

structure EndPath (a : Profile) (R η P : ℝ) (u v : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry u)
  derivMeas : Measurable (Function.uncurry v)
  slices : ∀ᵐ t ∂half, EndSlice (lengthAt R a.w t) (u t) (v t)
  bound : ∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (u t) + endNorm (lengthAt R a.w t) (v t) ≤
    P * Real.exp (-η*t)

variable {a : Profile} {R D η P Q : ℝ} {u v w z : ℝ → ℝ → ℝ}

theorem EndPath.one (h : EndPath a R η P u v) (hη : 0 < η) (hP : 0 ≤ P) (hp : P ≤ 1) :
    ∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (v t) ≤ 1 := by
  filter_upwards [h.bound,half_pos] with t ht h₀
  exact ((le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans ht).trans
    ((mul_le_of_le_one_right hP (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) h₀.le))).trans hp)

theorem EndReady.unit (H : EndReady a R D) {P η : ℝ} (hP : 0 ≤ P)
    (hp : Real.sqrt R * P ≤ endRadius D a.w η) : P ≤ 1 :=
  ((le_mul_of_one_le_left hP (Real.one_le_sqrt.mpr (by linarith [H.start] : 1 ≤ R))).trans
    hp).trans (min_le_left _ _)

theorem EndPath.data (h : EndPath a R η P u v) (H : EndReady a R D) (hη : 0 < η)
    (hP : 0 ≤ P) (hp : Real.sqrt R * P ≤ endRadius D a.w η) :
    LengthData a R D u v := by
  have hm := endSize_meas (length_cont R a.w).measurable h.meas h.derivMeas
  have hh : ∀ᵐ t ∂half, |lengthInput a R u v t| ≤
      (Real.sqrt (lengthAt R a.w t) + 2) * (P * Real.exp (-η*t)) := by
    filter_upwards [h.one hη hP (H.unit hP hp),h.bound] with t hv ht
    unfold lengthInput
    rw [abs_of_nonneg (endSize_nonneg _ _ _)]
    exact mul_le_mul (add_le_add le_rfl (hv.trans (by norm_num))) ht
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  obtain ⟨hi,hb⟩ := end_weight_abs H.speed hη (by linarith [H.start] : 1 ≤ R)
    hP hm.aestronglyMeasurable hh
  refine ⟨h.slices,hi,?_,fun _ hc hs => end_meas a (length_cont R a.w) H.long
    h.meas h.derivMeas h.slices hc hs⟩
  have hd := H.control.pos
  have hw := H.speed
  have hc : 0 < endCost a.w η := by unfold endCost; positivity
  refine (integral_mono hi hi.abs (fun _ => le_abs_self _)).trans (hb.trans ?_)
  change endCost a.w η * Real.sqrt R * P ≤ _
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _)) hc.le).trans_eq ?_
  field_simp

theorem EndPath.distance (h : EndPath a R η P u v) (j : EndPath a R η Q w z)
    (H : EndReady a R D) (hη : 0 < η) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : Real.sqrt R * P ≤ endRadius D a.w η) (hq : Real.sqrt R * Q ≤ endRadius D a.w η)
    {E : ℝ} (he : 0 ≤ E)
    (hd : ∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (u t-w t) +
      endNorm (lengthAt R a.w t) (v t-z t) ≤ E * Real.exp (-η*t)) :
    Integrable (lengthDist a R u v w z) half ∧
      (∫ t, lengthDist a R u v w z t ∂half) ≤ endCost a.w η * Real.sqrt R * E := by
  have hm := endDist_meas (length_cont R a.w).measurable h.meas h.derivMeas j.meas j.derivMeas
  have hy : ∀ᵐ t ∂half, |lengthDist a R u v w z t| ≤
      (Real.sqrt (lengthAt R a.w t) + 2) * (E * Real.exp (-η*t)) := by
    filter_upwards [h.one hη hP (H.unit hP hp),j.one hη hQ (H.unit hQ hq),hd] with t hv hz ht
    unfold lengthDist
    rw [abs_of_nonneg (endDist_nonneg _ _ _ _ _)]
    exact mul_le_mul (by linarith) ht
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  obtain ⟨hi,hb⟩ := end_weight_abs H.speed hη (by linarith [H.start] : 1 ≤ R)
    he hm.aestronglyMeasurable hy
  exact ⟨hi,(integral_mono hi hi.abs fun _ => le_abs_self _).trans hb⟩


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.data
#print axioms LengthGrowth.RotatingFront.Rows.Join.EndPath.distance

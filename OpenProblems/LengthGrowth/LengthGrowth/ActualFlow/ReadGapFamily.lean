import LengthGrowth.ActualFlow.ReadGapEnergy
import LengthGrowth.ActualFlow.ReadSource
import LengthGrowth.ActualFlow.ReadEnergy

/-! The perturbation estimate for the actual spatial jet of the response.
The fifth component can be merely square integrable. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 850000

variable {L b c C : ℝ} {v : ℝ → ℝ} {U : Fin 5 → ℝ → ℝ} {a : Profile}

private theorem jet_bound_inputs (hm : ∀ i, MemLp (U i) 2 (endMeasure L))
    (hj : ∀ᵐ x ∂endMeasure L, ∀ i, U i x = iteratedDeriv i.val v x) :
    MemLp (deriv v) 2 (endMeasure L) ∧ MemLp (iteratedDeriv 2 v) 2 (endMeasure L) ∧
    MemLp (iteratedDeriv 4 v) 2 (endMeasure L) := by
  have h (i : Fin 5) : MemLp (iteratedDeriv i.val v) 2 (endMeasure L) :=
    (hm i).ae_eq (hj.mono fun _ hx => hx i)
  have h₁ : MemLp (iteratedDeriv 1 v) 2 (endMeasure L) := h 1
  rw [iteratedDeriv_one] at h₁
  exact ⟨h₁,h 2,h 4⟩

theorem jetEnergy_le_rows (hL : 0 ≤ L) (hm : ∀ i, MemLp (U i) 2 (endMeasure L))
    (hj : ∀ᵐ x ∂endMeasure L, ∀ i, U i x = iteratedDeriv i.val v x) :
    jetEnergy L v ≤ ∑ i : Fin 5, (endNorm L (U i))^2 := by
  rw [jetEnergy, intervalIntegral.integral_of_le hL]
  have he : (∫ x in Ioc (0:ℝ) L,
      (v x)^2 + (deriv v x)^2 + (iteratedDeriv 2 v x)^2 + (iteratedDeriv 4 v x)^2) =
      (∫ x in Ioc (0:ℝ) L, (U 0 x)^2 + (U 1 x)^2 + (U 2 x)^2 + (U 4 x)^2) := by
    apply integral_congr_ae
    filter_upwards [hj] with x hx
    have h₀ : U 0 x = iteratedDeriv 0 v x := hx 0
    have h₁ : U 1 x = iteratedDeriv 1 v x := hx 1
    have h₂ : U 2 x = iteratedDeriv 2 v x := hx 2
    have h₄ : U 4 x = iteratedDeriv 4 v x := hx 4
    rw [h₀,h₁,h₂,h₄,iteratedDeriv_one,iteratedDeriv_zero]
  have h01 : Integrable (fun x => (U 0 x)^2 + (U 1 x)^2) (endMeasure L) :=
    (hm 0).integrable_sq.add (hm 1).integrable_sq
  have h012 : Integrable (fun x => (U 0 x)^2 + (U 1 x)^2 + (U 2 x)^2) (endMeasure L) :=
    h01.add (hm 2).integrable_sq
  have en (i : Fin 5) : (∫ x in Ioc (0:ℝ) L, (U i x)^2) = (endNorm L (U i))^2 :=
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  rw [he, integral_add h012 (hm 4).integrable_sq, integral_add h01 (hm 2).integrable_sq,
    integral_add (hm 0).integrable_sq (hm 1).integrable_sq, en 0, en 1, en 2, en 4]
  simp only [Fin.sum_univ_succ]
  change _ ≤ (endNorm L (U 0))^2 + ((endNorm L (U 1))^2 + ((endNorm L (U 2))^2 +
    ((endNorm L (U 3))^2 + ((endNorm L (U 4))^2 + 0))))
  linarith only [sq_nonneg (endNorm L (U 3))]

theorem LocalControl.square_jet (H : LocalControl a C) (ha : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hv : Continuous v)
    (hm : ∀ i, MemLp (U i) 2 (endMeasure L))
    (hj : ∀ᵐ x ∂endMeasure L, ∀ i, U i x = iteratedDeriv i.val v x) :
    MemLp (scaleGap a L b v) 2 (endMeasure L) ∧
    (∫ x in Ioc (0:ℝ) L, (scaleGap a L b v x)^2) ≤
      100 * (gapConstant a C)^2 * (nearScale L b)^2 * ∑ i : Fin 5, (endNorm L (U i))^2 := by
  obtain ⟨h₁,h₂,h₄⟩ := jet_bound_inputs hm hj
  obtain ⟨hi,hh⟩ := H.square_mem ha hL hb hv h₁ h₂ h₄
  exact ⟨hi,hh.trans (mul_le_mul_of_nonneg_left
    (jetEnergy_le_rows (zero_le_one.trans hL) hm hj) (by positivity))⟩

theorem LocalControl.square_lip_jet (H : LocalControl a C) (ha : Matching.Front a)
    (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2) (hv : Continuous v)
    (hm : ∀ i, MemLp (U i) 2 (endMeasure L))
    (hj : ∀ᵐ x ∂endMeasure L, ∀ i, U i x = iteratedDeriv i.val v x) :
    MemLp (fun x => scaleGap a L b v x - scaleGap a L c v x) 2 (endMeasure L) ∧
    (∫ x in Ioc (0:ℝ) L, (scaleGap a L b v x - scaleGap a L c v x)^2) ≤
      100 * (gapConstant a C)^2 * (b-c)^2 * ∑ i : Fin 5, (endNorm L (U i))^2 := by
  obtain ⟨h₁,h₂,h₄⟩ := jet_bound_inputs hm hj
  obtain ⟨hi,hh⟩ := H.square_lip_mem ha hL hb hc hv h₁ h₂ h₄
  exact ⟨hi,hh.trans (mul_le_mul_of_nonneg_left
    (jetEnergy_le_rows (zero_le_one.trans hL) hm hj) (by positivity))⟩

variable {R D η K M N J ρ F T : ℝ} (S : ReadFamily a R D η K M N J ρ F T)

theorem ReadFamily.gap_square (ha : Matching.Front a) (H : LocalControl a C) {g : Forcing}
    (hg : readBall a R D η K M N J ρ g) :
    ∀ᵐ t ∂half,
      MemLp (scaleGap a (lengthAt R a.w t) (S.offset g t) (S.u g t)) 2
        (endMeasure (lengthAt R a.w t)) ∧
      (∫ x in Ioc (0:ℝ) (lengthAt R a.w t),
        (scaleGap a (lengthAt R a.w t) (S.offset g t) (S.u g t) x)^2) ≤
        100 * (gapConstant a C)^2 * (nearScale (lengthAt R a.w t) (S.offset g t))^2 *
          ∑ i : Fin 5, (endNorm (lengthAt R a.w t) (S.init.P.pathJet g t i))^2 := by
  have hj := S.init.P.pathJet_identify S.init.modes S.domain.long S.domain.ready.speed.le g
  have hm := ae_all_iff.mpr (S.init.P.pathJet_mem (S.domain.bounds S.init.modes) g)
  filter_upwards [hj,hm,(S.spatial g).space] with t ht hu hs
  have hL : 1 ≤ lengthAt R a.w t := by linarith only [S.domain.ready.long t]
  exact H.square_jet ha hL ((S.law hg).small t) (v := S.u g t) hs.c₀ hu ht

#print axioms LocalControl.square_jet
#print axioms LocalControl.square_lip_jet
#print axioms ReadFamily.gap_square

end LengthGrowth.RotatingFront.Rows.Join

import LengthGrowth.ActualFlow.JoinFields

/-! The physical compact perturbation is determined by the pasted field
alone. On the core the triangle kernel only sees the left chart. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
open Matching Quarter

set_option maxHeartbeats 750000

def defectAt (a : Profile) (U : Fin 5 → Forcing) (t x : ℝ) : ℂ :=
  (c₂ (profileState a x) : ℂ) * U 2 t x +
  (c₁ (profileState a x) : ℂ) * U 1 t x +
  (c₀ (profileState a x) : ℂ) * U 0 t x +
  ∫ r, (integralKernel a.k (x,r) : ℂ) * U 0 t r ∂half

theorem defectAt_eq (a : Profile) {U : Fin 5 → Forcing} {d : D} {t x : ℝ}
    (hx : ∀ i, U i t x = d.val i x)
    (hi : ∀ᵐ r ∂half, r < x → U 0 t r = d.val 0 r) :
    defectAt a U t x = defect a d x := by
  rw [defectAt, defect, localPart, hx 2, hx 1, hx 0]
  congr 1
  apply integral_congr_ae
  filter_upwards [hi] with r hr
  by_cases h : r < x
  · rw [hr h]
  have he : (x,r) ∉ wedge := fun hw => h hw.2
  rw [integralKernel, triangle, indicator_of_notMem he, Complex.ofReal_zero, zero_mul, zero_mul]

theorem defect_field {a : Profile} {K : D →L[ℂ] H} (hk : Realization a K)
    {L : ℝ → ℝ} (hL : ∀ t, 1 ≤ L t) (R : Reflect L) (b : Localized L domain)
    (c : Localized L Edge.evenDomain) (p : Time D) (u : Time Edge.E) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, (core (L t) x : ℂ) * defectAt a (spaceField R b c p u) t x =
      (core (L t) x : ℂ) * K (p t) x := by
  filter_upwards [ae_all_iff.mpr (space_formula R b c p u)] with t ht
  have h : ∀ᵐ x ∂half, ∀ i, x ≤ L t/5 → spaceField R b c p u i t x = (p t).val i x := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [ht i] with x hx
    intro he
    rw [hx (show x < L t by linarith [hL t]), pastedJet_left (hL t) he]
    rfl
  filter_upwards [h,hk.action (p t)] with x hx ha
  rcases le_total (L t/5) x with he | he
  · rw [core_zero (hL t) he, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [ha, defectAt_eq a (d := p t) (fun i => hx i he) (by
    filter_upwards [h] with r hr
    exact fun hlt => hr 0 (hlt.le.trans he))]

#print axioms defectAt_eq
#print axioms defect_field

end LengthGrowth.RotatingFront.Rows.Join

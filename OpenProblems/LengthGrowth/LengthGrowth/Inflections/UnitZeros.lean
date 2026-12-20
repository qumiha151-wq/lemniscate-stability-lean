import LengthGrowth.Inflections.EventualSlope
import LengthGrowth.Inflections.StableQuarter

/-! # Transport the simple zeros to the fixed parameter interval -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open Edge Matching Quarter Corrector

theorem Single.normalize {f g : ℝ → ℝ} {L : ℝ} (h : 0 < L)
    (u : Single (fun s => f (s/L)) (fun s => g (s/L)/L) L) : Single f g 1 := by
  obtain ⟨a,b,s,i,c,v⟩ := u
  simp only [zero_div] at a b
  refine ⟨a,?_,s/L,⟨div_pos i.1 h,(div_lt_one h).mpr i.2⟩,?_,?_⟩
  · rwa [div_lt_iff₀ h,zero_mul] at b
  · rwa [lt_div_iff₀ h,zero_mul] at c
  intro x hx
  have e := v (x*L) ⟨mul_nonneg hx.1 h.le,mul_le_of_le_one_left h.le hx.2⟩
  rw [mul_div_cancel_right₀ _ h.ne',mul_eq_zero,or_iff_left h.ne',← eq_div_iff h.ne'] at e
  exact e

theorem fixed_zeros {a : Profile} (h : Clear a) {L : ℝ} (l : 400 ≤ L)
    {f g : ℝ → ℝ} (d : ∀ z, HasDerivAt f (g z) z) (i : f 0 = 0)
    (v : ∀ z ∈ Icc (0:ℝ) 1, |f z - a.k (L*z)| ≤ 1/100)
    (w : ∀ s ∈ Icc (0:ℝ) 48, |g (s/L)/L - a.p s| ≤ 1/100) : Single f g 1 := by
  have p : 0 < L := by linarith
  apply Single.normalize p
  refine h.stable (by linarith) ?_ (by simpa) ?_ w
  · intro s
    apply ((d (s/L)).comp s ((hasDerivAt_id' s).div_const L)).congr_deriv
    simp [div_eq_mul_inv]
  intro s hs
  have e := v (s/L) ⟨div_nonneg hs.1 p.le,(div_le_one p).mpr hs.2⟩
  rwa [mul_div_cancel₀ _ p.ne'] at e

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.Single.normalize
#print axioms LengthGrowth.Inflections.fixed_zeros

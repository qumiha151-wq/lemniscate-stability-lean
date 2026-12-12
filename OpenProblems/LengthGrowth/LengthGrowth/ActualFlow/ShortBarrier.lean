import LengthGrowth.ActualFlow.ShortLinear
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching

/-- Scalar comparison without differentiability at the endpoints. -/
theorem nondecreasing {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ w, HasDerivAt f w t ∧ 0 ≤ w) : f a ≤ f b := by
  have m : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
    · rw [interior_Icc]
      intro t ht
      obtain ⟨w,hw,_⟩ := hd t ht
      exact hw.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨w,hw,h⟩ := hd t ht
      rw [hw.deriv]
      exact h
  exact m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- A scalar upper barrier, strict at the initial time, meeting the error
at a later point. This does not require the control itself to be smooth. -/
structure Contact (c : Control) (e : ℝ → V4) (a b μ r : ℝ) where
  T : ℝ
  B : ℝ → ℝ
  time : T ∈ Ioc a b
  start : c.rho (e a) < B a
  finish : c.rho (e T) = B T
  major : ∀ s ∈ Icc a T, c.rho (e s) ≤ B s
  cont : Continuous B
  slope : ∀ s ∈ Ioo a T, ∃ w, HasDerivAt B w s ∧ μ*B s + c.C*r ≤ w

theorem contact_of_failure {c : Control} {e : ℝ → V4} {a b μ r : ℝ}
    (hab : a ≤ b) (hμ : 0 ≤ μ) (hr : 0 ≤ r) (he : ContinuousOn e (Icc a b))
    (bad : exp (μ*(b-a))*(c.rho (e a)+c.C*(b-a)*r) < c.rho (e b)) :
    Nonempty (Contact c e a b μ r) := by
  let F (s : ℝ) := c.rho (e s) / exp (μ*(s-a)) - c.C*(s-a)*r
  have hF : ContinuousOn F (Icc a b) := by
    unfold F
    exact ((c.cont.comp_continuousOn he).div (by fun_prop)
      (fun _ _ => (exp_pos _).ne')).sub (by fun_prop)
  obtain ⟨T,hT,peak⟩ := isCompact_Icc.exists_isMaxOn ⟨a,left_mem_Icc.mpr hab⟩ hF
  let B (s : ℝ) := exp (μ*(s-a))*(F T+c.C*(s-a)*r)
  have pos (s : ℝ) : exp (μ*(s-a)) ≠ 0 := (exp_pos _).ne'
  have same : c.rho (e T) = B T := by
    unfold B
    dsimp [F]
    rw [sub_add_cancel, mul_div_cancel₀ _ (pos T)]
  have sharp : c.rho (e a) < F b := by
    unfold F
    rw [lt_sub_iff_add_lt,lt_div_iff₀ (exp_pos _),mul_comm]
    exact bad
  have strict : c.rho (e a) < B a := by
    simpa only [B,sub_self,mul_zero,zero_mul,exp_zero,one_mul,add_zero] using
      sharp.trans_le (peak (right_mem_Icc.mpr hab))
  have lt : a < T := hT.1.lt_of_ne (by
    rintro rfl
    exact strict.ne same)
  refine ⟨⟨T,B,⟨lt,hT.2⟩,strict,same,?_,by unfold B; fun_prop,?_⟩⟩
  · intro s hs
    have mx : F s ≤ F T := peak ⟨hs.1,hs.2.trans hT.2⟩
    change c.rho (e s) / exp (μ*(s-a)) - c.C*(s-a)*r ≤ F T at mx
    rw [sub_le_iff_le_add,div_le_iff₀ (exp_pos _),mul_comm] at mx
    exact mx
  · intro s hs
    have der := (hasDerivAt_id' s).sub_const a
    refine ⟨μ*B s + exp (μ*(s-a))*(c.C*r),?_,?_⟩
    · apply (((der.const_mul μ).exp).mul
        (((der.const_mul c.C).mul_const r).const_add (F T))).congr_deriv
      unfold B
      ring
    · have ex : 1 ≤ exp (μ*(s-a)) := one_le_exp_iff.mpr
        (mul_nonneg hμ (sub_nonneg.mpr hs.1.le))
      exact add_le_add_right (le_mul_of_one_le_left (mul_nonneg c.nonneg hr) ex) _

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.contact_of_failure

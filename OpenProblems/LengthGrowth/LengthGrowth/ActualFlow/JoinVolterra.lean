import LengthGrowth.ActualFlow.JoinCutoff
import LengthGrowth.ActualFlow.JoinLeibniz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! One-sided Volterra localization and drift cancellation in the reflected chart. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

def tailTerm (c k u : ℝ → ℂ) (x : ℝ) : ℂ :=
  k x * ∫ s in (0:ℝ)..x, c s * u s

theorem tail_cutoff (c k u : ℝ → ℂ) {L x : ℝ} (hL : 1 ≤ L)
    (hk : ∀ y, L/5 ≤ y → k y = 0) (hx : 0 ≤ x) :
    tailTerm c k (fun s => (cutoff L s : ℂ) * u s) x =
      (cutoff L x : ℂ) * tailTerm c k u x := by
  unfold tailTerm
  rcases le_total (L/5) x with hy | hy
  · rw [hk x hy, zero_mul, zero_mul, mul_zero]
  rw [cutoff_one hL (show x ≤ 11*L/20 by linarith), Complex.ofReal_one, one_mul]
  apply congrArg (k x * ·)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx]
  intro s hs
  simp only [cutoff_one hL (show s ≤ 11*L/20 by linarith [hs.2]), Complex.ofReal_one, one_mul]

theorem tail_reflected (c k u : ℝ → ℂ) {L x : ℝ} (hL : 1 ≤ L)
    (hk : ∀ y, L/5 ≤ y → k y = 0) (hx : 0 ≤ x) :
    tailTerm c k (fun s => (cutoff L (L-s) : ℂ) * u (L-s)) x = 0 := by
  unfold tailTerm
  rcases le_total (L/5) x with hy | hy
  · rw [hk x hy, zero_mul]
  have he : (∫ s in (0:ℝ)..x, c s * ((cutoff L (L-s) : ℂ) * u (L-s))) =
      ∫ _s in (0:ℝ)..x, (0 : ℂ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    intro s hs
    simp only [cutoff_zero hL (show 3*L/4 ≤ L-s by linarith [hs.2]), Complex.ofReal_zero,
      zero_mul, mul_zero]
  simp [he]

def reverseJet (u : Fin 5 → ℂ) (i : Fin 5) : ℂ := (-1 : ℂ)^i.val * u i

theorem reverseJet_eq (f : ℝ → ℂ) (L x : ℝ) :
    (fun i : Fin 5 => iteratedDeriv i.val (fun y => f (L-y)) x) =
      reverseJet (fun i => iteratedDeriv i.val f (L-x)) := by
  funext i
  rw [iteratedDeriv_comp_const_sub, reverseJet]
  simp [Complex.real_smul]

theorem reverse_cancel (w : ℝ) (u : Fin 5 → ℂ) (v : ℂ) :
    v + (w : ℂ) * u 1 - applyJet (-w) (reverseJet u) = v - applyJet 0 u := by
  norm_num [applyJet, reverseJet]

variable {L : ℝ → ℝ} {w t x : ℝ} {f : ℝ × ℝ → ℂ} {T : (ℝ × ℝ) →L[ℝ] ℂ}

theorem reflected_time (dL : HasDerivAt L w t) (df : HasFDerivAt f T (t, L t - x)) :
    HasDerivAt (fun r => f (r, L r - x))
      (deriv (fun r => f (r, L t - x)) t + (w : ℂ) * deriv (fun y => f (t,y)) (L t - x)) t := by
  have ht : HasDerivAt (fun r => f (r, L t - x)) (T (1,0)) t :=
    df.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (L t - x)))
  have hx : HasDerivAt (fun y => f (t,y)) (T (0,1)) (L t - x) :=
    df.comp_hasDerivAt (L t - x)
      ((hasDerivAt_const (L t - x) t).prodMk (hasDerivAt_id' (L t - x)))
  have he : T (1,w) = T (1,0) + (w : ℂ) * T (0,1) := by
    rw [show ((1,w) : ℝ × ℝ) = (1,0) + w • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_add, map_smul, Complex.real_smul]
  rw [ht.deriv, hx.deriv, ← he]
  exact df.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (dL.sub_const x))

/-- The moving chart contributes exactly the first order part of the physical operator. -/
theorem reflected_drift (dL : HasDerivAt L w t) (df : HasFDerivAt f T (t, L t - x)) :
    deriv (fun r => f (r, L r - x)) t -
        applyJet (-w) (fun i => iteratedDeriv i.val (fun y => f (t, L t-y)) x) =
      deriv (fun r => f (r, L t - x)) t -
        applyJet 0 (fun i => iteratedDeriv i.val (fun y => f (t, y)) (L t-x)) := by
  rw [(reflected_time dL df).deriv, reverseJet_eq (fun y => f (t,y)) (L t) x]
  simpa using reverse_cancel w (fun i => iteratedDeriv i.val (fun y => f (t,y)) (L t-x))
    (deriv (fun r => f (r, L t - x)) t)

#print axioms tail_cutoff
#print axioms tail_reflected
#print axioms reverseJet_eq
#print axioms reflected_time
#print axioms reflected_drift

end LengthGrowth.RotatingFront.Rows.Join

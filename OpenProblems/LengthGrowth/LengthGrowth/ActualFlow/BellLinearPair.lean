import LengthGrowth.ActualFlow.GapRows
import LengthGrowth.ActualFlow.GapAction

/-! Simultaneous size and parameter-difference estimates for the two
evaluations of a linearized tail. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

structure BellPair (δ A x y : ℝ) : Prop where
  left : |x| ≤ A
  right : |y| ≤ A
  diff : |x-y| ≤ A*δ

namespace BellPair
variable {δ A B x y u v : ℝ}

theorem nonneg (h : BellPair δ A x y) : 0 ≤ A := (abs_nonneg _).trans h.left

theorem mono (h : BellPair δ A x y) (hδ : 0 ≤ δ) (ha : A ≤ B) : BellPair δ B x y :=
  ⟨h.left.trans ha,h.right.trans ha,h.diff.trans (mul_le_mul_of_nonneg_right ha hδ)⟩

theorem add (h : BellPair δ A x y) (k : BellPair δ B u v) :
    BellPair δ (A+B) (x+u) (y+v) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left k.left),
    (abs_add_le _ _).trans (add_le_add h.right k.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.diff k.diff)

theorem neg (h : BellPair δ A x y) : BellPair δ A (-x) (-y) := by
  refine ⟨by simpa using h.left,by simpa using h.right,?_⟩
  rw [show -x - -y = -(x-y) by ring,abs_neg]
  exact h.diff

theorem sub (h : BellPair δ A x y) (k : BellPair δ B u v) :
    BellPair δ (A+B) (x-u) (y-v) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : BellPair δ A x y) (k : BellPair δ B u v) :
    BellPair δ (2*A*B) (x*u) (y*v) := by
  have he : A*B ≤ 2*A*B := by linarith [mul_nonneg h.nonneg k.nonneg]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left k.left (abs_nonneg _) h.nonneg).trans he
  · rw [abs_mul]
    exact (mul_le_mul h.right k.right (abs_nonneg _) h.nonneg).trans he
  rw [show x*u-y*v = x*(u-v)+(x-y)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h.left k.diff (abs_nonneg _) h.nonneg)
    (mul_le_mul h.diff k.right (abs_nonneg _) ((abs_nonneg _).trans h.diff))).trans_eq (by ring)

theorem scale (h : BellPair δ A x y) (c : ℝ) : BellPair δ (|c| * A) (c*x) (c*y) := by
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h.left (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h.right (abs_nonneg _)
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.diff (abs_nonneg _)

private theorem scalar {f : ℝ → ℝ} (hx : 0 ≤ x) (hf : Continuous f)
    (h : ∀ r ∈ Icc 0 x, |f r| ≤ A) :
    |∫ r in (0:ℝ)..x, f r| ≤ x*A := by
  refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
    ((intervalIntegral.integral_mono_on hx (hf.abs.intervalIntegrable 0 x)
      (intervalIntegrable_const (c := A)) h).trans_eq ?_)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem integral {f g : ℝ → ℝ} (hx : 0 ≤ x) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ r ∈ Icc 0 x, BellPair δ A (f r) (g r)) :
    BellPair δ (x*A) (∫ r in (0:ℝ)..x, f r) (∫ r in (0:ℝ)..x, g r) := by
  refine ⟨scalar hx hf (fun r hr => (h r hr).left),scalar hx hg (fun r hr => (h r hr).right),?_⟩
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable 0 x) (hg.intervalIntegrable 0 x),
    mul_assoc]
  exact scalar hx (hf.sub hg) (fun r hr => (h r hr).diff)

end BellPair

#print axioms BellPair.mul
#print axioms BellPair.integral
end LengthGrowth.RotatingFront.Rows.Join

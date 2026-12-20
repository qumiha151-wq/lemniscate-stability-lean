import SolitonClassification.Gap.SlowCoefficient

/-! # Finite sums of waves with slow coefficients form a filtered algebra -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

inductive Degree (n : ℕ) : (ℝ → ℝ → Wave) → Prop
  | term {f : ℝ → ℝ → ℝ} (h : Coefficient n f) (P : Wave) : Degree n (fun x y => f x y • P)
  | add {F G} (h : Degree n F) (q : Degree n G) : Degree n (fun x y => F x y+G x y)

namespace Degree
variable {F G : ℝ → ℝ → Wave} {m n : ℕ}

theorem wave (P : Wave) : Degree 0 (fun _ _ => P) := by
  simpa only [one_smul] using term (Coefficient.constant 1) P

theorem neg (h : Degree n F) : Degree n (fun x y => -F x y) := by
  induction h with
  | term c P => simpa only [smul_neg] using term c (-P)
  | add _ _ a b => simpa only [neg_add_rev] using b.add a

theorem sub (h : Degree n F) (k : Degree n G) : Degree n (fun x y => F x y-G x y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem scale {f : ℝ → ℝ → ℝ} (h : Coefficient m f) (k : Degree n G) :
    Degree (m+n) (fun x y => f x y • G x y) := by
  induction k with
  | term c P => simpa only [smul_smul] using term (h.mul c) P
  | add _ _ a b => simpa only [smul_add] using a.add b

theorem mul (h : Degree m F) (k : Degree n G) : Degree (m+n) (fun x y => F x y*G x y) := by
  induction h with
  | term c P =>
    induction k with
    | term d Q => simpa only [smul_mul_smul_comm] using term (c.mul d) (P*Q)
    | add _ _ a b => simpa only [mul_add] using a.add b
  | add _ _ a b => simpa only [add_mul] using a.add b

theorem raise (h : Degree m F) (j : m≤n) : Degree n F := by
  induction h with
  | term c P => exact term (c.raise j) P
  | add _ _ a b => exact a.add b

end Degree

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Degree.mul
#print axioms ClosedSimilarity.Limits.Selected.Gap.Degree.scale

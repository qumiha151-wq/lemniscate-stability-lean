import LengthGrowth.TwoEnds.CosineMajorant
import LengthGrowth.ActualFlow.ModeDense

/-! # Determination by the mean and all positive cosine coefficients -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


def harm (i : ℕ) := (i:ℝ)*π

private def Vanish (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ i, modePair f (fun z => Real.cos (harm i*z)) = 0

variable {f g : ℝ → ℝ}

private theorem Vanish.integrable (h : Vanish f) (i : ℕ) :
    Integrable (fun z => f z * Real.cos (harm i*z)) (endMeasure 1) :=
  (read_mem h.1 1).integrable_mul (read_mem (by fun_prop) 1)

private theorem Vanish.add (h : Vanish f) (k : Vanish g) :
    Vanish (fun z => f z + g z) := by
  refine ⟨h.1.add k.1,fun i => ?_⟩
  unfold modePair
  simp only [add_mul]
  rw [integral_add (h.integrable i) (k.integrable i)]
  exact (congrArg₂ (· + ·) (h.2 i) (k.2 i)).trans (add_zero 0)

private theorem Vanish.mul_const (h : Vanish f) (c : ℝ) :
    Vanish (fun z => f z * c) := by
  refine ⟨h.1.mul continuous_const,fun i => ?_⟩
  have hz := h.2 i
  unfold modePair at hz ⊢
  simp only [mul_right_comm (f _) c]
  rw [integral_mul_const,hz,zero_mul]

private theorem Vanish.mul_cos (h : Vanish f) :
    Vanish (fun z => f z * Real.cos (Real.pi*z)) := by
  refine ⟨h.1.mul (by fun_prop),fun i => ?_⟩
  let prev (i : ℕ) := if i = 0 then 1 else i-1
  have he (z : ℝ) : f z * Real.cos (Real.pi*z) * Real.cos (harm i*z) =
      (1/2) * (f z * Real.cos (harm (i+1)*z) +
        f z * Real.cos (harm (prev i)*z)) := by
    cases i with
    | zero => simp [prev,harm]; ring
    | succ i =>
      have a : harm (i+1+1)*z = harm (i+1)*z + Real.pi*z := by simp [harm]; ring
      have b : harm (i+1-1)*z = harm (i+1)*z - Real.pi*z := by simp [harm]; ring
      rw [show prev (i+1) = i+1-1 by simp [prev],a,b,Real.cos_add,Real.cos_sub]
      ring
  have ha := h.2 (i+1)
  have hb := h.2 (prev i)
  unfold modePair at ha hb ⊢
  simp only [he]
  rw [integral_const_mul,integral_add (h.integrable _) (h.integrable _),ha,hb]
  ring

private theorem Vanish.mul_poly (h : Vanish f) (P : Polynomial ℝ) :
    Vanish (fun z => f z * P.eval (Real.cos (Real.pi*z))) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval_C]
    exact h.mul_const a
  | add p q hp hq =>
    simp only [Polynomial.eval_add,mul_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simpa only [Polynomial.eval_mul,Polynomial.eval_X,mul_assoc] using ih.mul_cos

theorem uniqueness (hu : Continuous u) (hv : Continuous v)
    (e : ∀ i, cosMode (harm i) u = cosMode (harm i) v) :
    EqOn u v (Icc 0 1) := by
  have k : Vanish (u-v) := by
    refine ⟨hu.sub hv,fun i => ?_⟩
    have h : Continuous (fun z => cos (harm i*z)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id')
    have m := read_mem h 1
    simp only [modePair,Pi.sub_apply,sub_mul]
    rw [integral_sub (f := fun z => u z * cos (harm i*z)) (g := fun z => v z * cos (harm i*z))
      ((read_mem hu 1).integrable_mul m) ((read_mem hv 1).integrable_mul m)]
    exact sub_eq_zero.mpr (e i)
  apply fun z hz => sub_eq_zero.mp (mode_dense k.1 ?_ z hz)
  intro F
  have r := (k.mul_poly F).2 0
  simp only [modePair,harm,Nat.cast_zero,zero_mul,Real.cos_zero,mul_one] at r
  exact r

end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.uniqueness

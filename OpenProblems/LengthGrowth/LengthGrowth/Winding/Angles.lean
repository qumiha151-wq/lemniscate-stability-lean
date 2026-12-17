import LengthGrowth.Winding.Force
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {L C ε : ℝ} {K k : ℝ → ℝ} {X T P : ℝ → ℂ}

def spin (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*I)
def circle (a : ℝ) := spin a * (-I)
def phase (L : ℝ) (k : ℝ → ℝ) (z : ℝ) := ∫ u in (1:ℝ)..z, L*k u
def tail (s : ℝ) := Real.exp (-(1/8)*s)

theorem spin_norm (a : ℝ) : ‖spin a‖ = 1 := norm_exp_ofReal_mul_I _

theorem spin_d (a : ℝ) : HasDerivAt spin (spin a * I) a := by
  apply ((hasDerivAt_id' a).ofReal_comp.mul_const I).cexp.congr_deriv
  simp [spin]

theorem spin_lip (a b : ℝ) : ‖spin a - spin b‖ ≤ |a-b| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (spin_d x).hasDerivWithinAt)
    (C := 1) (fun x _ => by rw [norm_mul,spin_norm,norm_I,one_mul])
    (mem_univ b) (mem_univ a)
  simpa only [one_mul,Real.norm_eq_abs] using h

theorem tail_cont : Continuous tail := by unfold tail; fun_prop
theorem tail_pos (s : ℝ) : 0 < tail s := Real.exp_pos _

theorem tail_integral (L a b : ℝ) :
    ∫ u in a..b, L*tail (L*u) = 8*(tail (L*a)-tail (L*b)) := by
  have h (x : ℝ) : HasDerivAt (fun u => -8*tail (L*u)) (L*tail (L*x)) x := by
    apply ((((hasDerivAt_id' x).const_mul L).const_mul (-(1/8))).exp.const_mul (-8)).congr_deriv
    unfold tail
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((show Continuous (fun u => L * tail (L*u)) from
      continuous_const.mul (tail_cont.comp (continuous_const.mul continuous_id'))).intervalIntegrable a b)]
  ring

theorem RoundEnd.nonneg (r : RoundEnd K P C) : 0 ≤ C := zero_le_one.trans r.one

theorem RoundEnd.bounded (r : RoundEnd K P C) (s : ℝ) (hs : 0 ≤ s) :
    ‖P s‖ ≤ C+1 := by
  have h : ‖P s + I‖ ≤ C :=
    (r.tail _ hs).trans (mul_le_of_le_one_right r.nonneg (Real.exp_le_one_iff.mpr (by linarith)))
  apply (norm_le_norm_sub_add (P s) (-I)).trans
  rw [sub_neg_eq_add,norm_neg,norm_I]
  exact add_le_add_left h _

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.spin_lip
#print axioms LengthGrowth.Winding.tail_integral
#print axioms LengthGrowth.Winding.RoundEnd.bounded

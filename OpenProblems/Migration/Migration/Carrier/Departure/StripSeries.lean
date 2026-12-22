import Migration.Carrier.Departure.AmplitudeCalculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Uniform differentiation of the squared-amplitude series on a fixed strip -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section
namespace Strip
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set Parameters} {f g : Parameters → E} {b : Parameters → F}
  {m i : ℕ} {z : Parameters}

def band := Ioo (-(1/2:ℝ)) (1/2)
def domain : Set Parameters := band ×ˢ univ
theorem opened : IsOpen domain := isOpen_Ioo.prod isOpen_univ

theorem square_bound {a : ℝ} (p : a ∈ band) : a^2 < 1 := by
  have b : |a| < 1/2 := abs_lt.mpr p
  nlinarith [abs_nonneg a,sq_abs a]

def term (i k : ℕ) (a : ℝ) : ℝ := (k.descFactorial i : ℝ) * a^(k-i)
def major (i : ℕ) : ℝ := (∑' n : ℕ, (n:ℝ)^i * (1/2:ℝ)^n) * ((1/2:ℝ)^i)⁻¹

theorem term_d (i k : ℕ) (a : ℝ) : HasDerivAt (term i k) (term (i+1) k a) a := by
  apply (((hasDerivAt_id' a).fun_pow (k-i)).const_mul _).congr_deriv
  rw [term,Nat.descFactorial_succ,Nat.cast_mul,show k-i-1 = k-(i+1) by omega]
  ring

theorem term_bound (i k : ℕ) {a : ℝ} (h : a ∈ band) : ‖term i k a‖ ≤ major i := by
  have p : |a| < 1/2 := abs_lt.mpr h
  have w : 0 ≤ major i := by
    unfold major
    exact mul_nonneg (tsum_nonneg fun _ => by positivity) (by positivity)
  by_cases b : k < i
  · simpa [term,Nat.descFactorial_eq_zero_iff_lt.mpr b] using w
  have e := summable_pow_mul_geometric_of_norm_lt_one i
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  rw [term,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ k.descFactorial i),Real.norm_eq_abs]
  refine le_trans (mul_le_mul (show (k.descFactorial i:ℝ) ≤ (k:ℝ)^i by
    exact_mod_cast Nat.descFactorial_le_pow k i)
    (pow_le_pow_left₀ (abs_nonneg _) p.le _) (by positivity) (by positivity)) ?_
  rw [pow_sub₀ (1/2:ℝ) (by norm_num) (not_lt.mp b),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (e.le_tsum k (fun _ _ => by positivity)) (by positivity)

end Strip

end

/-! ## Positive powers of the squared parameter and all their amplitude derivatives -/

section
namespace Strip
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set Parameters} {f g : Parameters → E} {b : Parameters → F}
  {m i : ℕ} {z : Parameters}

/-- Coefficients of strictly positive powers of the physical amplitude. -/
structure Coeff where
  row : ℕ → ℝ → ℝ
  cont : ∀ n, Continuous (row n)
  bound : ℕ → ℝ
  sum : Summable bound
  size : ∀ n x, ‖row n x‖ ≤ bound n

namespace Coeff

variable (A B : Coeff) (i : ℕ)

def value (A : Coeff) (i : ℕ) (z : Parameters) :=
  ∑' n, term i (2*(n+1)) z.1 * A.row n z.2

theorem bound_term (n : ℕ) (a x : ℝ) (h : a ∈ band) :
    ‖term i (2*(n+1)) a * A.row n x‖ ≤ major i * A.bound n := by
  rw [norm_mul]
  exact mul_le_mul (term_bound _ _ h) (A.size _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (term_bound i 0 h))

theorem summable (a x : ℝ) (h : a ∈ band) :
    Summable (fun n => term i (2*(n+1)) a * A.row n x) :=
  Summable.of_norm_bounded (A.sum.mul_left (major i))
    (fun n => A.bound_term i n a x h)

theorem continuous : ContinuousOn (A.value i) domain :=
  continuousOn_tsum
    (f:=fun n (z : Parameters) => term i (2*(n+1)) z.1 * A.row n z.2)
    (fun n => (((continuous_iff_continuousAt.mpr
      fun a => (term_d i (2*(n+1)) a).continuousAt).comp continuous_fst).mul
      ((A.cont n).comp continuous_snd)).continuousOn)
    (A.sum.mul_left (major i)) (fun n z p => A.bound_term i n z.1 z.2 p.1)

theorem derivative : Along domain (A.value i) (A.value (i+1)) := by
  intro z p
  exact hasDerivAt_tsum_of_isPreconnected
    (g:=fun n a => term i (2*(n+1)) a * A.row n z.2)
    (g':=fun n a => term (i+1) (2*(n+1)) a * A.row n z.2)
    (A.sum.mul_left (major (i+1))) (t:=band) isOpen_Ioo isPreconnected_Ioo
    (fun n a _ => (term_d _ _ a).mul_const _)
    (fun n a q => A.bound_term _ n _ _ q)
    p.1 (A.summable i _ _ p.1) p.1

theorem layers : Layers 0 domain (A.value 0) :=
  from_rows opened A.value
    (fun i => contDiffOn_zero.mpr (A.continuous i)) A.derivative

end Coeff

end Strip

end

/-! ## Spatial differentiation commutes with every amplitude derivative -/

section
namespace Strip
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set Parameters} {f g : Parameters → E} {b : Parameters → F}
  {m i : ℕ} {z : Parameters}

namespace Coeff

variable (A B : Coeff)

/-- The functional identity is required only on the open strip. -/
theorem recover (f : Parameters → ℝ) (e : EqOn f (A.value 0) domain) :
    Layers 0 domain f := A.layers.congr opened e

theorem across (d : ∀ n x, HasDerivAt (A.row n) (B.row n x) x) (i : ℕ) :
    Across domain (A.value i) (B.value i) := by
  intro z p
  exact hasDerivAt_tsum_of_isPreconnected
    (g:=fun n x => term i (2*(n+1)) z.1 * A.row n x)
    (g':=fun n x => term i (2*(n+1)) z.1 * B.row n x)
    (B.sum.mul_left (major i)) isOpen_univ isPreconnected_univ
    (fun n x _ => (d n x).const_mul _)
    (fun n x _ => B.bound_term _ n _ _ p.1)
    (mem_univ z.2) (A.summable i _ _ p.1) (mem_univ z.2)

theorem derivatives {f g : Parameters → ℝ} (e : EqOn f (A.value 0) domain)
    (l : EqOn g (B.value 0) domain)
    (d : ∀ n x, HasDerivAt (A.row n) (B.row n x) x) (i : ℕ) :
    Across domain (ampD^[i] f) (ampD^[i] g) := by
  have u := (ampD_iter_congr opened e i).trans (iter_rows opened A.value A.derivative i)
  have v := (ampD_iter_congr opened l i).trans (iter_rows opened B.value B.derivative i)
  intro z p
  rw [v p]
  exact (A.across B d i z p).congr_of_eventuallyEq
    (Eventually.of_forall fun x => u (show (z.1,x) ∈ domain from ⟨p.1,mem_univ _⟩))

end Coeff

end Strip

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Strip.term_bound
#print axioms MigrationGeometry.Carrier.Departure.Strip.Coeff.layers
#print axioms MigrationGeometry.Carrier.Departure.Strip.Coeff.derivatives

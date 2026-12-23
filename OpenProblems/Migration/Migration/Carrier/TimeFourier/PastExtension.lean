import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! # Reflection of past profiles preserving exponential decay and matching finite jets -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeFourier

section
open Polynomial

def node (i : ℕ) : ℝ := -((i:ℝ)+1)

theorem node_le (i : ℕ) : node i ≤ -1 := by
  unfold node
  linarith [(Nat.cast_nonneg (α:=ℝ) i)]

theorem node_inj : Function.Injective node := by
  intro a b h
  simpa [node] using h

def coeff (m i : ℕ) : ℝ :=
  (Lagrange.basis (Finset.range (m+1)) node i).eval 1

theorem moment {j m : ℕ} (h : j≤m) :
    ∑ i ∈ Finset.range (m+1), coeff m i * node i ^ j = 1 := by
  have d : (Polynomial.X^j : ℝ[X]).degree < ((Finset.range (m+1)).card : WithBot ℕ) := by
    rw [degree_X_pow,Finset.card_range]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h)
  have e := congrArg (fun f : ℝ[X] => f.eval 1) (Lagrange.eq_interpolate node_inj.injOn d)
  simp only [eval_pow,eval_X,one_pow,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] at e
  refine Eq.trans ?_ e.symm
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end

/-! ## A reflection on the entire positive half-line with exponential decay -/

section
variable {m j : ℕ} {f g : ℝ → ℝ} {x y A : ℝ}

def reflected (m j : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range (m+1), coeff m i * node i^j * f (node i*x)

def extend (m j : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  if x ≤ 0 then f x else reflected m j f x

theorem past (h : x≤0) : extend m j f x = f x := if_pos h

theorem future (e : j≤m) (h : 0≤x) : extend m j f x = reflected m j f x := by
  rcases h.eq_or_lt with rfl | h
  · rw [past le_rfl,reflected]
    simp only [mul_zero,←Finset.sum_mul,moment e,one_mul]
  exact if_neg h.not_ge

theorem goes_back (h : 0≤x) (i : ℕ) : node i*x ≤ -x := by
  simpa using mul_le_mul_of_nonneg_right (node_le i) h

def cost (m j : ℕ) :=
  1 + ∑ i ∈ Finset.range (m+1), |coeff m i * node i^j|

theorem cost_ge (m j : ℕ) : 1 ≤ cost m j := le_add_of_nonneg_right (by positivity)

theorem decay (a : 0≤A) (b : ∀ x : ℝ, x≤0 → |f x| ≤ A*exp (x/2)) (m j : ℕ) (x : ℝ) :
    |extend m j f x| ≤ cost m j * A * exp (-|x|/2) := by
  rcases le_or_gt x 0 with h|h
  · rw [past h,abs_of_nonpos h,neg_neg,mul_assoc]
    exact (b x h).trans (le_mul_of_one_le_left (by positivity) (cost_ge _ _))
  rw [extend,if_neg h.not_ge,abs_of_pos h,reflected,cost,mul_assoc,add_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((show _ ≤ (∑ i ∈ Finset.range (m+1), |coeff m i * node i^j|) * (A * exp (-x/2)) from ?_).trans
      (le_add_of_nonneg_left (by positivity)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  have u := goes_back h.le i
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (b _ (u.trans (neg_nonpos.mpr h.le))).trans
  gcongr

end

/-! ## Exact derivative matching on both sides of zero -/

section
variable {m j : ℕ} {f g : ℝ → ℝ} {x y A : ℝ}

theorem reflected_derivative (a : 0≤x)
    (h : ∀ y : ℝ, y≤0 → HasDerivWithinAt f (g y) (Iic 0) y) :
    HasDerivWithinAt (reflected m j f) (reflected m (j+1) g x) (Ici 0) x := by
  unfold reflected
  apply HasDerivWithinAt.fun_sum
    (A:=fun i y => coeff m i * node i^j * f (node i*y))
  intro i _
  have s : MapsTo (fun t => node i * t) (Ici 0) (Iic 0) :=
    fun _ ht => (goes_back ht i).trans (neg_nonpos.mpr ht)
  have w := (h _ (s a)).comp x ((hasDerivAt_id' x).const_mul (node i)).hasDerivWithinAt s
  apply (w.const_mul (coeff m i * node i^j)).congr_deriv
  ring

theorem extension_derivative (e : j<m)
    (h : ∀ y : ℝ, y≤0 → HasDerivWithinAt f (g y) (Iic 0) y) (x : ℝ) :
    HasDerivAt (extend m j f) (extend m (j+1) g x) x := by
  have l (a : x≤0) :
      HasDerivWithinAt (extend m j f) (extend m (j+1) g x) (Iic 0) x := by
    rw [past a]
    exact (h x a).congr_of_mem (fun _ b => past b) a
  have r (a : 0≤x) :
      HasDerivWithinAt (extend m j f) (extend m (j+1) g x) (Ici 0) x := by
    rw [future e a]
    exact (reflected_derivative a h).congr_of_mem (fun _ b => future e.le b) a
  rcases lt_trichotomy x 0 with a|a|a
  · exact (l a.le).hasDerivAt (Iic_mem_nhds a)
  · simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using (l a.le).union (r a.ge)
  · exact (r a.le).hasDerivAt (Ici_mem_nhds a)

def jet (m j : ℕ) (f : ℝ → ℝ) := extend m j (iteratedDerivWithin j f (Iic 0))

theorem jet_derivative (e : j<m) (h : ContDiffOn ℝ ∞ f (Iic 0)) (x : ℝ) :
    HasDerivAt (jet m j f) (jet m (j+1) f x) x := by
  apply extension_derivative e
  intro y b
  rw [iteratedDerivWithin_succ]
  exact (h.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) (uniqueDiffOn_Iic 0)
    y b).hasDerivWithinAt

theorem jet_zero (m : ℕ) (h : x≤0) : jet m 0 f x = f x := by
  rw [jet,past h,iteratedDerivWithin_zero]

end

end TimeFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeFourier.moment
#print axioms MigrationGeometry.Carrier.TimeFourier.past
#print axioms MigrationGeometry.Carrier.TimeFourier.future
#print axioms MigrationGeometry.Carrier.TimeFourier.decay
#print axioms MigrationGeometry.Carrier.TimeFourier.extension_derivative
#print axioms MigrationGeometry.Carrier.TimeFourier.jet_derivative

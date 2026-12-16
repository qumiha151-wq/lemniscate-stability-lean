import Mathlib.Algebra.MvPolynomial.Eval
import SolitonClassification.CanonicalInflection

/-! A positive moment cone for bounded polynomial constraints. The tests
are linear in the moments, even when the original equations are nonlinear.
Only coordinate masks, their products, and rational squares are used. -/

noncomputable section
open MvPolynomial
namespace ClosedSimilarity.ShapeMoments

variable {ι : Type*}
abbrev Poly (ι : Type*) := MvPolynomial ι ℚ
abbrev State (ι : Type*) := Poly ι →ₗ[ℚ] ℝ

def value (x : ι → ℝ) : State ι := (aeval x).toLinearMap

@[simp] theorem value_C (x : ι → ℝ) (q : ℚ) : value x (C q) = q := by
  simp [value]
@[simp] theorem value_X (x : ι → ℝ) (i : ι) : value x (X i) = x i := by
  simp [value]
@[simp] theorem value_one (x : ι → ℝ) : value x 1 = 1 := by
  simp [value]
@[simp] theorem value_mul (x : ι → ℝ) (p q : Poly ι) :
    value x (p*q) = value x p * value x q := by simp [value]

variable {R : ℚ} {S : Set (Poly ι)} {L P : State ι}

inductive Mask (R : ℚ) : Poly ι → Prop
  | unit : Mask R 1
  | plus {m} (i : ι) : Mask R m → Mask R (m * (C R + X i))
  | minus {m} (i : ι) : Mask R m → Mask R (m * (C R - X i))

structure Positive (R : ℚ) (S : Set (Poly ι)) (L : State ι) : Prop where
  square : ∀ {m}, Mask R m → ∀ p, 0 ≤ L (m*(p*p))
  tests : ∀ {m}, Mask R m → ∀ p ∈ S, 0 ≤ L (m*p)

def Feasible (R : ℚ) (S : Set (Poly ι)) (x : ι → ℝ) : Prop :=
  (∀ i, |x i| ≤ (R:ℝ)) ∧ ∀ p ∈ S, 0 ≤ value x p

/-- The ray is normalized by its mass. Every positive summand is
a scalar multiple. This formulation also includes a zero summand. -/
structure Pure (R : ℚ) (S : Set (Poly ι)) (L : State ι) : Prop extends Positive R S L where
  mass : L 1 = 1
  ray : ∀ P : State ι, Positive R S P → Positive R S (L - P) →
    ∀ p, P p = P 1 * L p

theorem Positive.mass_nonneg (h : Positive R S L) : 0 ≤ L 1 := by
  simpa only [one_mul] using h.square .unit 1

theorem Positive.sq (h : Positive R S L) (p : Poly ι) : 0 ≤ L (p*p) := by
  simpa only [one_mul] using h.square .unit p

theorem Positive.test (h : Positive R S L) {p} (hp : p ∈ S) : 0 ≤ L p := by
  simpa only [one_mul] using h.tests .unit p hp

theorem mask_nonneg {x : ι → ℝ} (b : ∀ i, |x i| ≤ (R:ℝ))
    {m} (h : Mask R m) : 0 ≤ value x m := by
  induction h with
  | unit => simp
  | plus i _ ih =>
    rw [value_mul,map_add,value_C,value_X]
    exact mul_nonneg ih (by linarith [(abs_le.mp (b i)).1])
  | minus i _ ih =>
    rw [value_mul,map_sub,value_C,value_X]
    exact mul_nonneg ih (sub_nonneg.mpr (abs_le.mp (b i)).2)

theorem Feasible.positive {x : ι → ℝ} (h : Feasible R S x) :
    Positive R S (value x) where
  square := by
    intro m hm p
    rw [value_mul,value_mul]
    exact mul_nonneg (mask_nonneg h.1 hm) (mul_self_nonneg _)
  tests := by
    intro m hm p hp
    rw [value_mul]
    exact mul_nonneg (mask_nonneg h.1 hm) (h.2 p hp)

theorem scalar_const (L : State ι) (c : ℚ) (p : Poly ι) :
    L (C c*p) = (c:ℝ)*L p := by
  rw [← smul_eq_C_mul,map_smul,Rat.smul_def]

theorem const_mass (L : State ι) (c : ℚ) :
    L (C c) = (c:ℝ)*L 1 := by
  simpa only [mul_one] using scalar_const L c 1

theorem Pure.feasible (h : Pure R S L) (eq : L=value (fun i => L (X i))) :
    Feasible R S (fun i => L (X i)) := by
  constructor
  · intro i
    have a := h.square (.plus i .unit) 1
    have b := h.square (.minus i .unit) 1
    simp only [one_mul,mul_one,map_add,map_sub,const_mass,h.mass] at a b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro p hp
    rw [←eq]
    exact h.test hp

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Feasible.positive
#print axioms ClosedSimilarity.ShapeMoments.Pure.feasible

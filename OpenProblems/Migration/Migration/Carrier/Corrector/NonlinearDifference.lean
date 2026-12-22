import Migration.Carrier.Corrector.CurvatureDifferences

/-! # Quantitative nonlinear Lipschitz control with a small principal error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Corrector

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

variable {R P Q : BaseJet a b}
structure Bounded (N : ℤ) (j : ℕ) (R : BaseJet a b) (K : ℝ) : Prop where
  one : 1 ≤ K
  first : Cap N j R.z K
  inv : Cap N j R.z⁻¹ K
  unit : R.z*R.z⁻¹ = 1
  second : Cap N j R.z₂ K
  third : Cap N j R.z₃ K
  fourth : Cap N j R.z₄ K
  tangent : Cap N j R.tangent K
  penalty : Cap N j R.penalty K

structure Near (N : ℤ) (j : ℕ) (R P : BaseJet a b) (δ : ℝ) : Prop where
  first : Cap N j (P.z - R.z) δ
  second : Cap N j (P.z₂ - R.z₂) δ
  third : Cap N j (P.z₃ - R.z₃) δ
  fourth : Cap N j (P.z₄ - R.z₄) δ
  tangent : P.tangent = R.tangent
  penalty : P.penalty = R.penalty

structure Distance (N : ℤ) (j : ℕ) (W : Wiener.Field a b) (P Q : BaseJet a b) (ρ : ℝ) : Prop where
  first : Cap N j (W*(P.z-Q.z)) ρ
  second : Cap N j (W*(P.z₂-Q.z₂)) ρ
  third : Cap N j (W*(P.z₃-Q.z₃)) ρ

variable (u₀ : Bounded N j R K) (x : Near N j R P δ) (y : Near N j R Q δ)
   (h : δ ≤ 1) (d : K*δ ≤ 1/2) (n : 0 < N)

theorem near_self (h : 0 ≤ δ) : Near N j R R δ := by
  have e (f : Wiener.Field a b) : Cap N j (f-f) δ := by
    rw [sub_self]
    exact (Wiener.Bound.zero _ _ _).enlarge h
  exact ⟨e _,e _,e _,e _,rfl,rfl⟩

theorem near_bound (a : Cap N j f K) (p : Cap N j (g-f) δ) (d : δ ≤ 1) :
    Cap N j g (K+1) := by
  have r := a.add p
  rw [add_sub_cancel] at r
  exact r.enlarge (add_le_add_right d _)

include u₀ x n d
theorem Near.regular (p : Cylinder a b) : P.z p ≠ 0 := by
  have e := (cap_perturb n u₀.inv ((mul_comm _ _).trans u₀.unit) x.first d).2
  intro m
  have t : P.z p*(P.z p)⁻¹ = 1 := congrFun e p
  simp [m] at t

omit u₀ x n d
theorem near_pair (k : 1 ≤ K) (h : δ ≤ 1)
    (c : Cap N j f K) (p : Cap N j (u-f) δ) (q : Cap N j (v-f) δ)
    (l : Cap N j (W*(u-v)) ρ) : Tested N j W ρ u v (K+1) :=
  ⟨near_bound c p h,near_bound c q h,l.enlarge
    (le_mul_of_one_le_left l.nn (by linarith))⟩

end

/-! ## Uniformity across arbitrary real weights, periods and small perturbations -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

variable {R P Q : BaseJet a b}

variable (u₀ : Bounded N j R K) (x : Near N j R P δ) (y : Near N j R Q δ)
   (h : δ ≤ 1) (d : K*δ ≤ 1/2) (n : 0 < N) (m : Distance N j W P Q ρ)

def inputSize (K : ℝ) := K+1+(2*K+2*K*(2*K)*(K+1))

theorem input_nn (k : 0 ≤ K) : 0 ≤ inputSize K := by unfold inputSize; positivity

include u₀ x y h d n m
theorem near_samples : Samples N j W ρ P Q (inputSize K) := by
  have a := u₀.first.nn
  have b := m.first.nn
  have e : K+1 ≤ inputSize K := le_add_of_nonneg_right (by positivity)
  have g : K ≤ inputSize K := (le_add_of_nonneg_right zero_le_one).trans e
  have v := near_pair u₀.one h u₀.first x.first y.first m.first
  refine samples (v.enlarge e b) ?_
    ((near_pair u₀.one h u₀.second x.second y.second m.second).enlarge e b)
    ((near_pair u₀.one h u₀.third x.third y.third m.third).enlarge e b) ?_ ?_
  · exact (v.close b n u₀.inv u₀.unit d x.first y.first).enlarge
      (le_add_of_nonneg_left (by positivity)) b
  · rw [x.tangent,y.tangent]
    exact tested_same (u₀.tangent.enlarge g) b
  rw [x.penalty,y.penalty]
  exact tested_same (u₀.penalty.enlarge g) b

theorem distance_bound (c : StablePrices (inputSize K) A) (s : star W = W) :
    Cap N j (W*(coeff P - coeff Q)) (A*ρ) ∧
    Cap N j (W*(lower P - lower Q)) (A*ρ) := by
  obtain ⟨p,q⟩ := c s m.first.nn (near_samples u₀ x y h d n m)
  exact ⟨p.change,q.change⟩

end

/-! ## The highest derivative has a small coefficient -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

variable {R P Q : BaseJet a b}

variable (u₀ : Bounded N j R K) (x : Near N j R P δ) (y : Near N j R Q δ)
   (h : δ ≤ 1) (d : K*δ ≤ 1/2) (n : 0 < N) (m : Distance N j W P Q ρ)


variable {α : Wiener.Field a b} {ε τ : ℝ}
   (c : StablePrices (inputSize K) A) (e : Cap N j (coeff R-α) ε)
   (s : star W = W) (r : Cap N j (W*(P.z₄-Q.z₄)) τ)

def remainderTerm (α : Wiener.Field a b) (P : BaseJet a b) :=
  (coeff P-α)*P.z₄+lower P

include u₀ x h d n c e
theorem coefficient_delta : Cap N j (coeff P-α) (A*δ+ε) := by
  have z : Distance N j 1 P R δ := by
    constructor <;> rw [one_mul]
    · exact x.first
    · exact x.second
    exact x.third
  have t := (distance_bound u₀ x (near_self x.first.nn) h d n z c (star_one _)).1
  rw [one_mul] at t
  have u := t.add e
  rwa [sub_add_sub_cancel] at u

include y m s r

theorem nonlinear_difference :
    Cap N j (W*(remainderTerm α P-remainderTerm α Q))
      ((A*δ+ε)*τ + A*ρ*(K+1) + A*ρ) := by
  have l := coefficient_delta u₀ x h d n c e
  obtain ⟨v,b⟩ := distance_bound u₀ x y h d n m c s
  rw [show W*(remainderTerm α P-remainderTerm α Q) =
    (coeff P-α)*(W*(P.z₄-Q.z₄)) + W*(coeff P-coeff Q)*Q.z₄ +
      W*(lower P-lower Q) by unfold remainderTerm; ring]
  exact ((l.mul r).add (v.mul (near_bound u₀.fourth y.fourth h))).add b

end

end Corrector

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Corrector.Near.regular
#print axioms MigrationGeometry.Carrier.Corrector.near_pair
#print axioms MigrationGeometry.Carrier.Corrector.distance_bound
#print axioms MigrationGeometry.Carrier.Corrector.coefficient_delta
#print axioms MigrationGeometry.Carrier.Corrector.nonlinear_difference

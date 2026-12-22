import Migration.Carrier.Corrector.WeightedDifferences

/-! # A common Lipschitz constant for curvature, gauge and length terms -/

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

open Modulation Release
variable {X : Type} {U : Set (X → ℂ)} {q r s : X → ℂ}

def reciprocalSquare (z : ℂ) := z⁻¹*conj z⁻¹

theorem reciprocalSquare_eq (z : ℂ) : reciprocalSquare z = (((‖z‖^2:ℝ)⁻¹:ℝ):ℂ) := by
  rw [reciprocalSquare,map_inv₀,← mul_inv,Complex.mul_conj',Complex.ofReal_inv,Complex.ofReal_pow]

theorem rule_cubic (h : Rule U U false q) (d : Rule U U false r) (v : Rule U U false s) :
    Rule U U false (fun x => (Modulation.cubic (q x) (r x) (s x) : ℂ)) := by
  simp only [Modulation.cubic,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_mul_inv]
  have a := v.imag.sub ((h.real.scalar 3).mul d.imag)
  have b := a.sub (d.real.mul h.imag)
  have c := b.add (((h.real.pow 2).scalar 2).mul h.imag)
  exact c.add ((h.imag.pow 3).mul (Rule.constant (2:ℂ)⁻¹))

theorem rule_lower (h : Rule U U false q) (d : Rule U U false r) :
    Rule U U false (fun x => (lowerTerm (q x) (r x):ℂ)) := by
  have a := d.sub (h.pow 2)
  have b := (h.scalar (-3)).mul d
  have c := b.add ((h.pow 3).scalar 2)
  simp only [lowerTerm,← neg_mul]
  exact rule_cubic h a c

theorem rule_square (d : Rule U U false (fun x => (q x)⁻¹)) :
    Rule U U false (fun x => reciprocalSquare (q x)) := d.mul d.conjugate

theorem rule_speed (d : Rule U U false (fun x => (q x)⁻¹)) :
    Rule U U false (fun x => (speedScale (q x):ℂ)) := by
  simp only [speed_formula]
  exact (rule_square d).pow 2

end

/-! ## Explicit algebraic inputs of the physical vector equation -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Modulation Release

structure Arguments where
  slope : ℂ
  second : ℂ
  third : ℂ
  tangent : ℂ
  penalty : ℂ

namespace Arguments
def atoms : Set (Arguments → ℂ) :=
  {slope,fun p => (p.slope)⁻¹,second,third,tangent,penalty}

def principalPart (p : Arguments) : ℂ := speedScale p.slope
def lowPart (p : Arguments) : ℂ :=
  nonlinear p.slope p.second p.third - p.tangent*p.slope -
    p.penalty*(reciprocalSquare p.slope*p.second)

theorem principal_rule : Rule atoms atoms false principalPart :=
  rule_speed (q:=slope) (Rule.weak (by simp [atoms]))

theorem low_rule : Rule atoms atoms false lowPart := by
  have d : Rule atoms atoms false slope := Rule.weak (by simp [atoms])
  have i : Rule atoms atoms false (fun p => (p.slope)⁻¹) := Rule.weak (by simp [atoms])
  have u : Rule atoms atoms false second := Rule.weak (by simp [atoms])
  have v : Rule atoms atoms false third := Rule.weak (by simp [atoms])
  have t : Rule atoms atoms false tangent := Rule.weak (by simp [atoms])
  have z : Rule atoms atoms false penalty := Rule.weak (by simp [atoms])
  have r := rule_lower (u.mul i) (v.mul i)
  have s := principal_rule.mul ((r.scalar Complex.I).mul d)
  unfold lowPart nonlinear
  simp only [div_eq_mul_inv]
  exact (s.sub (t.mul d)).sub (z.mul ((rule_square (q:=slope) i).mul u))

end Arguments

end

/-! ## Uniform weighted Lipschitz constants for the physical coefficients -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Modulation Release

structure BaseJet (a b : ℝ) where
  z : Wiener.Field a b
  z₂ : Wiener.Field a b
  z₃ : Wiener.Field a b
  z₄ : Wiener.Field a b
  tangent : Wiener.Field a b
  penalty : Wiener.Field a b

def coeff (R : BaseJet a b) : Wiener.Field a b := fun p => speedScale (R.z p)

def arg (R : BaseJet a b) (p : Cylinder a b) : Arguments :=
  ⟨R.z p,R.z₂ p,R.z₃ p,R.tangent p,R.penalty p⟩

def lower (R : BaseJet a b) := probes Arguments.lowPart (arg R)

variable {R P Q : BaseJet a b}
def Samples (N : ℤ) (j : ℕ) (W : Wiener.Field a b) (ρ : ℝ) (P Q : BaseJet a b) (K : ℝ) :=
  ∀ h ∈ Arguments.atoms, Tested N j W ρ (probes h (arg P)) (probes h (arg Q)) K

theorem samples (z : Tested N j W ρ P.z Q.z K) (i : Tested N j W ρ P.z⁻¹ Q.z⁻¹ K)
    (s : Tested N j W ρ P.z₂ Q.z₂ K) (t : Tested N j W ρ P.z₃ Q.z₃ K)
    (g : Tested N j W ρ P.tangent Q.tangent K) (k : Tested N j W ρ P.penalty Q.penalty K) :
    Samples N j W ρ P Q K := by
  intro f m
  simp only [Arguments.atoms,mem_insert_iff,mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact z
  · exact i
  · exact s
  · exact t
  · exact g
  · exact k

def StablePrices (K A : ℝ) :=
  ∀ {a b : ℝ} {W : Wiener.Field a b} {ρ : ℝ} {N : ℤ} {j : ℕ} {P Q : BaseJet a b},
    star W = W → 0 ≤ ρ → Samples N j W ρ P Q K →
    Tested N j W ρ (coeff P) (coeff Q) A ∧ Tested N j W ρ (lower P) (lower Q) A

theorem fixed_prices (k : 0 ≤ K) : ∃ A, 0 ≤ A ∧ StablePrices K A := by
  obtain ⟨A,s,p⟩ := rule_bound Arguments.principal_rule k
  obtain ⟨B,t,q⟩ := rule_bound Arguments.low_rule k
  refine ⟨A+B,add_nonneg s t,?_⟩
  intro a b W ρ N j P Q r d h
  exact ⟨(p r d (arg P) (arg Q) h).enlarge (le_add_of_nonneg_right t) d,
    (q r d (arg P) (arg Q) h).enlarge (le_add_of_nonneg_left s) d⟩

end

end Corrector

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Corrector.reciprocalSquare_eq
#print axioms MigrationGeometry.Carrier.Corrector.rule_lower
#print axioms MigrationGeometry.Carrier.Corrector.rule_speed
#print axioms MigrationGeometry.Carrier.Corrector.Arguments.principal_rule
#print axioms MigrationGeometry.Carrier.Corrector.Arguments.low_rule
#print axioms MigrationGeometry.Carrier.Corrector.fixed_prices

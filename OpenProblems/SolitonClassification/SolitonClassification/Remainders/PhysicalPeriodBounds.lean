import SolitonClassification.Remainders.ModelGains
import SolitonClassification.Excess.LogarithmicArc

/-! # Finite-stress lower bounds in the original units -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}

def lowerCoeff := (1:ℝ)/(18*omega0)

theorem lowerCoeff_pos : 0<lowerCoeff :=
  one_div_pos.mpr (mul_pos (by norm_num) omega0_pos)

theorem minimum_id : 2*D+2/omega0=minLength := by
  unfold minLength halfTime
  ring

theorem length_gain (p : Profile) :
    minLength+lowerCoeff*logTerm |axis p|≤2*D+moment p 1/omega0 := by
  have h := logarithmic_gain (abs_nonneg (axis p))
  rw [even_ideal] at h
  rw [←minimum_id,moment_eq,add_assoc,lowerCoeff,
    show 1/(18*omega0)*logTerm |axis p|=logTerm |axis p|/18/omega0 by ring,←add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h omega0_pos.le)

theorem energy_gain (p : Profile) :
    D*(4/3+|axis p|^2)≤D*moment p 3 := by
  rw [moment_eq,sq_abs]
  exact mul_le_mul_of_nonneg_left (cubic_gain _) D_pos.le

theorem exponent (p : Profile) (n : ℕ) :
    μ p^2*p.A^n=p.A^((n:ℝ)-4/3) := by
  rw [mesh_square,Real.rpow_sub p.Ap,Real.rpow_natCast,div_eq_mul_inv (p.A^n),mul_comm]

theorem physical_errors (p : Profile) :
    μ p^2*p.A=p.A^(-(1:ℝ)/3) ∧
    μ p^2*p.A^3=p.A^((5:ℝ)/3) ∧ μ p^2*p.H=p.A^((2:ℝ)/3) := by
  have a := exponent p 1
  have b := exponent p 3
  have c := exponent p 2
  rw [p.A_sq] at c
  norm_num at a b c ⊢
  exact ⟨a,b,c⟩

end

/-! ## The length, bending and inflection estimates in original units -/

section
open Excess
open Complex (I)
local notation "μ" => Excess.mesh
variable {p : Profile} {P : ℕ → Profile} {x y t s L C B M X K H κ ε a b e u v r : ℝ}
variable {d : Dial} {F G : ℝ → ℂ} {i : e^2=1}
local notation "p₁" => (one_pow 2 : (1:ℝ)^2=1)
local notation "m₁" => (by norm_num : (-1:ℝ)^2=1)
variable {n : ℕ}
variable {φ : ℝ → ℝ} {f : Stage p C} {q : ℝ}

def zeroCount (p : Profile) := (p.zerosOn 0 p.length (crossings p.c.k)).ncard

/-- The three estimates in arclength units. The displayed powers of A are
respectively -1/3, 5/3 and 2/3. The period may have arbitrary multiplicity. -/
theorem physical_period_remainders :
    ∃ K : ℝ, 0<K ∧ ∃ R : ℝ, ∀ p : Profile, R≤p.A →
    (2*D*(1+1/γ)*p.A+lowerCoeff*p.A*logTerm |axis p|≤p.c.period+K*p.A^(-(1:ℝ)/3)) ∧
    (D*(4/3+|axis p|^2)*p.A^3≤p.bending+K*p.A^((5:ℝ)/3)) ∧
    √(3*π/8)*(1+|axis p|^2)*p.A^2≤(zeroCount p:ℝ)+K*p.A^((2:ℝ)/3) := by
  obtain ⟨K,k,T,h⟩ := closed_period_remainders
  refine ⟨K,k,max T 1,?_⟩
  intro p j
  have a := (le_max_left _ _).trans j
  have b := (le_max_right _ _).trans j
  obtain ⟨u,v,w⟩ := h p (a.trans (by rw [←p.A_sq];nlinarith only [b]))
  obtain ⟨e,f,g⟩ := physical_errors p
  have l := mul_le_mul_of_nonneg_right ((length_gain p).trans u) p.Ap.le
  have m := mul_le_mul_of_nonneg_right ((energy_gain p).trans v) (pow_nonneg p.Ap.le 3)
  have n := mul_le_mul_of_nonneg_right w p.Hp.le
  rw [add_mul,add_mul,Profile.length,div_mul_cancel₀ _ p.Ap.ne',mul_assoc K,e,minLength_eq] at l
  rw [add_mul,Profile.energy,div_mul_cancel₀ _ (pow_ne_zero _ p.Ap.ne'),mul_assoc K,f] at m
  change kappaStar*(1+|axis p|^2)*p.H≤((zeroCount p:ℝ)/p.H+K*μ p^2)*p.H at n
  rw [add_mul,div_mul_cancel₀ _ p.Hp.ne',mul_assoc K,g,kappaStar] at n
  rw [p.A_sq]
  exact ⟨by linarith only [l],m,n⟩

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.length_gain
#print axioms ClosedSimilarity.Limits.Remainders.energy_gain
#print axioms ClosedSimilarity.Limits.Remainders.physical_errors
#print axioms ClosedSimilarity.Limits.Remainders.physical_period_remainders

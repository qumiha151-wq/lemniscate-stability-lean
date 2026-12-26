import SolitonClassification.Remainders.PeakPhaseError
import SolitonClassification.Limits.WindowCounts
import SolitonClassification.Limits.PeakFrequency
import SolitonClassification.Limits.InflectionUnit

/-! # The normalized finite-stress estimates for a closed period -/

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
namespace Lap
variable (g : Lap p C X)
include g

theorem half_count (k : Profile.universal≤C) :
    ∃ φ : ℝ → ℝ, (∀ x∈Icc g.backTime g.outTime, HasDerivAt φ (p.slow.clock x) x) ∧
    2*μ p^3*(φ g.outTime-φ g.backTime)≤cycle*(p.periodInflections+μ p^2) := by
  have w := p.windowData g.high
  rw [scale_eq] at w
  have j := p.physical_roots (Z:=crossings p.c.k) Subset.rfl (fun _ j => j.1)
  obtain ⟨φ,f,b⟩ := count_clock w j (g.order.1.trans g.order.2) (fun x => g.threshold k)
  rw [(p.zeros_bij _ _ _).ncard_eq] at b
  refine ⟨φ,f,?_⟩
  have a := p.subinflections g.high p.lap g.inside 0
  rw [zero_add] at a
  change p.normalizedCount g.backTime g.outTime (crossings p.c.k)≤p.periodInflections at a
  unfold Profile.normalizedCount at a
  rw [div_eq_mul_one_div,←cube] at a
  have s := pow_le_pow_of_le_one (Excess.mesh_pos p).le g.small.le (by decide : 2≤(3:ℕ))
  have r := mul_le_mul_of_nonneg_left b (pow_nonneg (Excess.mesh_pos p).le 3)
  linarith only [r,mul_le_mul_of_nonneg_left (add_le_add a s) cycle_pos.le]

theorem frequency (k : Profile.universal≤C) :
    √2*(2*ideal (axis p) 2 (π/2))≤omega0*cycle*(p.periodInflections+μ p^2)+
      (π*Profile.universal+√2*274008*C^5)*μ p^2 := by
  obtain ⟨φ,l,h⟩ := g.half_count k
  have a := g.phase_integral p₁ l
  have b := g.phase_integral m₁ l
  simp only [one_mul] at a
  simp only [neg_one_mul] at b
  unfold Span.outTime Span.backTime at h
  linarith only [a,b,mul_le_mul_of_nonneg_left h omega0_pos.le,
    mul_le_mul_of_nonneg_left (g.moments (n:=2) (by decide) (by decide)) (Real.sqrt_nonneg 2)]
end Lap

end

/-! ## Exact quadratic moment and counting coefficient -/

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

theorem ideal_sq (v : ℝ) : ideal v 2 (π/2)=π/4*(1+v^2) := by
  unfold ideal
  simp_rw [ellipse_sq]
  rw [intervalIntegral.integral_add (f:=fun x => cos x^2) (g:=fun x => v^2*sin x^2)
    ((continuous_cos.pow 2).intervalIntegrable ..)
    ((continuous_const.mul (continuous_sin.pow 2)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,integral_cos_sq,integral_sin_sq,cos_pi_div_two,
    sin_zero]
  ring

def countErrorBound (C : ℝ) := 1+(π*Profile.universal+√2*274008*C^5)/(omega0*cycle)

theorem Lap.count (g : Lap p C X) (k : Profile.universal≤C) :
    kappaStar*(1+axis p^2)≤p.periodInflections+countErrorBound C*μ p^2 := by
  have h := g.frequency k
  rw [ideal_sq] at h
  have e : omega0*cycle*kappaStar=√2*(π/2) := by
    rw [←kappa_value]
    calc
      _ = √2*(π/2)*(omega0*omega0⁻¹)*(cycle*cycle⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ omega0_pos.ne',mul_inv_cancel₀ cycle_pos.ne',mul_one,mul_one]
  have a := mul_pos omega0_pos cycle_pos
  apply le_of_mul_le_mul_left _ a
  rw [←mul_assoc,e,countErrorBound,mul_add (omega0*cycle),←mul_assoc (omega0*cycle) (1+_),mul_add (omega0*cycle),
    mul_div_cancel₀ _ a.ne']
  linarith only [h]

end

/-! ## The three normalized inequalities with a common constant -/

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
/-- Both halves are included, with nonnegative transverse parameter. -/
def moment (p : Profile) (n : ℕ) :=
  ∫ x in -(π/2)..π/2, amplitude |axis p| x^n

theorem moment_eq (p : Profile) (n : ℕ) :
    moment p n=2*ideal (axis p) n (π/2) := by
  have h : Continuous (fun x => amplitude (axis p) x^n) := (ell_cont _).pow _
  have e := intervalIntegral.integral_comp_neg (fun x => amplitude (axis p) x^n)
    (a:=(0:ℝ)) (b:=π/2)
  simp only [ell_even,neg_zero] at e
  unfold moment ideal
  simp only [ell_abs]
  rw [←intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ (0:ℝ))
    (h.intervalIntegrable _ _),←e,two_mul]

/-- Uniform in the choice of peak, the winding and the length of the period. -/
theorem closed_period_remainders :
    ∃ K : ℝ, 0<K ∧ ∃ R : ℝ, ∀ p : Profile, R≤p.H →
    (2*D+moment p 1/omega0≤p.length+K*μ p^2) ∧
    (D*moment p 3≤p.energy+K*μ p^2) ∧
    kappaStar*(1+|axis p|^2)≤p.periodInflections+K*μ p^2 := by
  obtain ⟨B,b,h⟩ := arc_estimates
  obtain ⟨C,a,m⟩ := ((eventually_ge_atTop Profile.universal).and uniform_lap).exists
  obtain ⟨R,v⟩ := m.exists
  let K := max (max 1 (lengthError C)) (max (energyError C B) (countErrorBound C))
  have e : 1≤K := (le_max_left ..).trans (le_max_left ..)
  have i : lengthError C≤K := (le_max_right ..).trans (le_max_left ..)
  have j : energyError C B≤K := (le_max_left ..).trans (le_max_right ..)
  have k : countErrorBound C≤K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,zero_lt_one.trans_le e,R,?_⟩
  intro p u
  obtain ⟨X,g⟩ := v p u
  have r := g.bending b (h p g.high _ _ (g.order.1.trans g.order.2).le)
  rw [moment_eq,moment_eq,mul_left_comm D 2,←mul_assoc 2 D,sq_abs]
  have z := sq_nonneg (μ p)
  exact ⟨g.length.trans (by gcongr),r.trans (by gcongr),(g.count a).trans (by gcongr)⟩

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.Lap.half_count
#print axioms ClosedSimilarity.Limits.Remainders.Lap.frequency
#print axioms ClosedSimilarity.Limits.Remainders.ideal_sq
#print axioms ClosedSimilarity.Limits.Remainders.Lap.count
#print axioms ClosedSimilarity.Limits.Remainders.moment_eq
#print axioms ClosedSimilarity.Limits.Remainders.closed_period_remainders

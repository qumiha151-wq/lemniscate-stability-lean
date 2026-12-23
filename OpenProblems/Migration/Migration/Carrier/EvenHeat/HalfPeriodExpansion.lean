import Migration.Carrier.SpatialDifference.LocalizedOddFields
import Mathlib.Analysis.Fourier.AddCircle

/-! # Exact cosine expansion of mean-free data of period pi -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace EvenHeat

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
local instance halfPeriod : Fact (0 < π) := ⟨Real.pi_pos⟩

def wave (n : ℤ) (q : ℝ) := phase (2*n*q)
def cf (f : ℝ → ℂ) (n : ℤ) :=
  (π:ℂ)⁻¹ * ∫ q in -(π/2)..π/2, wave (-n) q * f q

def realField (u : ℝ → ℝ) (q : ℝ) : ℂ := ↑(u q)
def mean (u : ℝ → ℝ) := π⁻¹ * ∫ q in -(π/2)..π/2, u q
def coef (u : ℝ → ℝ) (i : ℕ) := 2 * (cf (realField u) (i+1)).re
def harmonic (i : ℕ) := freq 2 i
def rate (i : ℕ) := heatRate 2 i

theorem wave_norm (n : ℤ) (q : ℝ) : ‖wave n q‖=1 := phase_norm _
theorem wave_cont (n : ℤ) : Continuous (wave n) := by unfold wave phase; fun_prop

theorem wave_eq (n : ℤ) (q : ℝ) : fourier n (q : AddCircle π) = wave n q := by
  rw [fourier_coe_apply,wave,phase]
  have p : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  congr 1
  field_simp

theorem wave_nat (i : ℕ) (q : ℝ) : wave (i+1) q = phase (harmonic i*q) := by
  unfold wave harmonic freq
  push_cast
  congr 1
  ring

def circle (d : Continuous f) (p : Function.Periodic f π) : C(AddCircle π,ℂ) :=
  ⟨p.lift,continuous_coinduced_dom.mpr d⟩

theorem circle_eq (d : Continuous f) (p : Function.Periodic f π) (q : ℝ) :
    circle d p (q : AddCircle π) = f q := p.lift_coe q

theorem circle_coeff (d : Continuous f) (p : Function.Periodic f π) :
    fourierCoeff (circle d p) = cf f := by
  funext n
  rw [fourierCoeff_eq_intervalIntegral _ _ (-(π/2)),show -(π/2)+π=π/2 by ring,
    Complex.real_smul,one_div,Complex.ofReal_inv,cf]
  simp only [wave_eq,circle_eq,smul_eq_mul]

theorem reconstruct (d : Continuous f) (p : Function.Periodic f π) (s : Summable (cf f))
    (q : ℝ) : HasSum (fun n => cf f n * wave n q) (f q) := by
  have b : Summable (fourierCoeff (circle d p)) := by rwa [circle_coeff]
  simpa only [circle_coeff,circle_eq,smul_eq_mul,wave_eq] using
    has_pointwise_sum_fourier_series_of_summable b (q : AddCircle π)

end

/-! ## Pair the opposite frequencies of a real even field -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}

theorem wave_zero (q : ℝ) : wave 0 q = 1 := by simp [wave,phase]

theorem wave_neg (n : ℤ) (q : ℝ) : wave (-n) q = wave n (-q) := by
  simp [wave]

theorem wave_conj (n : ℤ) (q : ℝ) : conj (wave n q) = wave (-n) q := by
  simp [wave,phase,←Complex.exp_conj,map_ofNat]

theorem cf_neg (s : ∀ q, f (-q)=f q) (n : ℤ) : cf f (-n) = cf f n := by
  have e := intervalIntegral.integral_comp_neg (a:=-(π/2)) (b:=π/2)
    (fun q => wave n q * f q)
  rw [cf,cf,neg_neg]
  simp only [neg_neg,s] at e
  simp only [wave_neg,e]

theorem cf_conj (u : ℝ → ℝ) (n : ℤ) : conj (cf (realField u) n) = cf (realField u) (-n) := by
  have p : -(π/2)≤π/2 := by linarith [pi_pos]
  rw [cf,cf,intervalIntegral.integral_of_le p,intervalIntegral.integral_of_le p,map_mul,
    ←integral_conj]
  simp only [map_mul,map_inv₀,wave_conj,realField,Complex.conj_ofReal]

theorem cf_real (s : ∀ q, u (-q)=u q) (n : ℤ) :
    ((cf (realField u) n).re:ℂ) = cf (realField u) n :=
  Complex.conj_eq_iff_re.mp ((cf_conj _ n).trans
    (cf_neg (f:=realField u) (fun q => congrArg Complex.ofReal (s q)) n))

theorem cf_zero (u : ℝ → ℝ) : cf (realField u) 0 = (mean u:ℂ) := by
  simp only [cf,neg_zero,wave_zero,one_mul,realField,intervalIntegral.integral_ofReal,
    mean,Complex.ofReal_mul,Complex.ofReal_inv]

theorem coef_cf (s : ∀ q, u (-q)=u q) (i : ℕ) :
    (coef u i:ℂ) = 2*cf (realField u) (i+1) := by
  rw [coef,Complex.ofReal_mul,Complex.ofReal_ofNat,cf_real s]

theorem pair (s : ∀ q, u (-q)=u q) (i : ℕ) (q : ℝ) :
    cf (realField u) (i+1) * wave (i+1) q +
      cf (realField u) (-(i+1)) * wave (-(i+1)) q =
        ↑(coef u i*cos (harmonic i*q)) := by
  rw [cf_neg (f:=realField u) (fun y => congrArg Complex.ofReal (s y)),wave_neg,
    ←mul_add,wave_nat,wave_nat,mul_neg,phase_cos,Complex.ofReal_mul,coef_cf s]
  ring

end

/-! ## The nonconstant cosine series recovers the exact mean-free terminal value -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}

theorem of_real_cont (d : Continuous u) : Continuous (realField u) :=
  Complex.continuous_ofReal.comp d

theorem of_real_period (p : Function.Periodic u π) : Function.Periodic (realField u) π :=
  fun q => congrArg Complex.ofReal (p q)

theorem cosine_sum (d : Continuous u) (p : Function.Periodic u π) (s : ∀ q, u (-q)=u q)
    (a : Summable (cf (realField u))) (q : ℝ) :
    HasSum (fun i => coef u i*cos (harmonic i*q)) (u q - mean u) := by
  have b := (reconstruct (of_real_cont d) (of_real_period p) a q).nat_add_neg
  have y := (hasSum_nat_add_iff' 1).mpr b
  apply Complex.hasSum_ofReal.mp
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,Finset.sum_range_one,neg_zero,
    pair s,wave_zero,cf_zero,mul_one] at y
  rwa [show (↑(u q-mean u):ℂ) =
      realField u q + ↑(mean u) - (↑(mean u) + ↑(mean u)) by unfold realField; push_cast; ring]

theorem harmonic_ge (i : ℕ) : 2≤harmonic i := freq_ge 2 i
theorem harmonic_pos (i : ℕ) : 0<harmonic i := by linarith [harmonic_ge i]

theorem harmonic_eq (i : ℕ) : harmonic i = 2*((i:ℝ)+1) := by unfold harmonic freq; ring

theorem rate_ge (i : ℕ) : 1≤rate i := heatRate_ge le_rfl i

theorem rate_le (i : ℕ) : rate i ≤ harmonic i^2 :=
  sub_le_self _ zero_le_one

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.circle_coeff
#print axioms MigrationGeometry.Carrier.EvenHeat.reconstruct
#print axioms MigrationGeometry.Carrier.EvenHeat.cf_real
#print axioms MigrationGeometry.Carrier.EvenHeat.pair
#print axioms MigrationGeometry.Carrier.EvenHeat.cosine_sum

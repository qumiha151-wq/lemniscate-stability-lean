import Migration.Carrier.TimeSynthesis.HeatKernels

/-! # A finite differentiation threshold for all frequency moments and all shift weights -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeSynthesis

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
variable {M D η ζ W : ℝ} {p r ℓ : ℕ}

open TimeAlgebra

def width (N : ℝ) := N^(48/100:ℝ)
def cutoff (N : ℝ) := N^(74/100:ℝ)
def penalty (N ζ : ℝ) := 1+|ζ|/width N

theorem width_ge (n : 1≤N) : 1≤width N := one_le_rpow n (by norm_num)
theorem speed_ge (n : 1≤N) : 1≤speed N := one_le_rpow n (by norm_num)
theorem width_pos (n : 1≤N) : 0<width N := zero_lt_one.trans_le (width_ge n)
theorem speed_pos (n : 1≤N) : 0<speed N := zero_lt_one.trans_le (speed_ge n)
theorem width_le (n : 1≤N) : width N≤N^2 := by
  rw [←Real.rpow_two]
  exact rpow_le_rpow_of_exponent_le n (by norm_num)
theorem width_cut (n : 1≤N) : width N≤cutoff N :=
  rpow_le_rpow_of_exponent_le n (by norm_num)
theorem cutoff_pos (n : 1≤N) : 0<cutoff N := (width_pos n).trans_le (width_cut n)
theorem penalty_ge (n : 1≤N) (ζ : ℝ) : 1≤penalty N ζ :=
  le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (width_pos n).le)
theorem scale_penalty (n : 1≤N) (ζ : ℝ) : scale N ζ≤penalty N ζ :=
  add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg _) (width_pos n) (width_le n)) _

theorem large_shift (n : 1≤N) (r : width N≤|ζ|) :
    1 ≤ |ζ| / speed N ∧ |ζ| ≤ (|ζ| / speed N)^48 ∧
    penalty N ζ ≤ 2*(|ζ| / speed N) := by
  have a := width_pos n
  have p := speed_pos n
  have l : speed N≤width N := rpow_le_rpow_of_exponent_le n (by norm_num)
  have u : 1 ≤ |ζ| / speed N := (one_le_div p).mpr (l.trans r)
  refine ⟨u,?_,?_⟩
  · have h : (width N / speed N)^47 = speed N := by
      have v := zero_lt_one.trans_le n
      unfold width speed
      rw [←rpow_sub v,←rpow_mul_natCast v.le]
      norm_num
    have k : speed N ≤ (|ζ| / speed N)^47 :=
      h.symm.le.trans (pow_le_pow_left₀ (div_nonneg a.le p.le)
        (div_le_div_of_nonneg_right r p.le) _)
    rw [show 48=47+1 by rfl,pow_succ]
    exact (mul_div_cancel₀ |ζ| p.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right k (zero_le_one.trans u))
  · unfold penalty
    linarith [div_le_div_of_nonneg_left (abs_nonneg ζ) p l]

def expense (r : ℕ) (C : ℝ) := 2^(r+1)*C^(r+48)

theorem expense_ge (h : 1≤C) (r : ℕ) : 2^r≤expense r C :=
  le_trans (pow_le_pow_right₀ (by norm_num) (by omega : r≤r+1))
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))

theorem expense_pos (h : 1≤C) (r : ℕ) : 0<expense r C := by
  have := zero_lt_one.trans_le h
  unfold expense
  positivity

end

/-! ## Arbitrarily many polynomial frequency-shift weights and moments under one envelope -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
variable {M D η ζ W : ℝ} {p r ℓ : ℕ}

open TimeAlgebra

namespace Decay
variable (a : Decay J B (C*TimeSynthesis.speed N) U) (n : 1≤N) (c : 1≤C)
include a n c

theorem penalty_bound (h : r+48≤J) (ζ : ℝ) :
    penalty N ζ ^ r * ((1+|ζ|)*‖U ζ‖) ≤ expense r C * B := by
  have i := a.pos
  have v := zero_le_one.trans (penalty_ge n ζ)
  rcases le_total |ζ| (width N) with e|e
  · have z : penalty N ζ ≤ 2 := by
      unfold penalty
      linarith [(div_le_one (width_pos n)).mpr e]
    exact mul_le_mul ((pow_le_pow_left₀ v z r).trans (expense_ge c r))
      (a.first ζ) (by positivity) (expense_pos c r).le
  obtain ⟨y,b,d⟩ := large_shift n e
  have p := speed_pos n
  let x := |ζ| / TimeSynthesis.speed N
  have u : x^(r+48) * ‖U ζ‖ ≤ B*C^(r+48) := by
    have q := a.fast (r+48) h ζ
    rw [mul_pow,←mul_assoc] at q
    unfold x
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact q
  have k : 1+|ζ|≤2*x^48 := by change |ζ|≤x^48 at b; linarith [width_ge n]
  calc
    _ ≤ (2*x)^r * ((2*x^48)*‖U ζ‖) :=
      mul_le_mul (pow_le_pow_left₀ v d r) (mul_le_mul_of_nonneg_right k (norm_nonneg _))
        (by positivity) (by unfold x; positivity)
    _ = 2^(r+1) * (x^(r+48)*‖U ζ‖) := by rw [mul_pow,pow_succ,pow_add]; ring
    _ ≤ 2^(r+1) * (B*C^(r+48)) := mul_le_mul_of_nonneg_left u (by positivity)
    _ = _ := by unfold expense; ring

theorem weighted (h : r+k+48≤J) (ζ : ℝ) :
    penalty N ζ ^ r * ‖U ζ‖ ≤ expense (r+k) C * B * envelope k N ζ := by
  have v := scale_pos N ζ
  have y := zero_le_one.trans (penalty_ge n ζ)
  rw [envelope,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  calc
    _ = (penalty N ζ ^ r * scale N ζ ^ k) * ((1+|ζ|)*‖U ζ‖) := by ring
    _ ≤ _ := by
      apply le_trans _ (a.penalty_bound n c h ζ)
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ v.le (scale_penalty n ζ) k) (pow_nonneg y r)) (by positivity)

theorem moments (h : r+i+k+48≤J) (ζ : ℝ) :
    penalty N ζ ^ r * (|ζ| ^ i * ‖U ζ‖) ≤
      width N ^ i * expense (r+i+k) C * B * envelope k N ζ := by
  have p := width_pos n
  have v := zero_le_one.trans (penalty_ge n ζ)
  have y : |ζ| ≤ width N*penalty N ζ := by
    rw [penalty,mul_add,mul_one,mul_div_cancel₀ _ p.ne']
    linarith
  calc
    _ ≤ penalty N ζ ^ r * ((width N*penalty N ζ)^i * ‖U ζ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (abs_nonneg _) y i) (norm_nonneg _)) (pow_nonneg v _)
    _ = width N ^ i * (penalty N ζ ^ (r+i)*‖U ζ‖) := by rw [mul_pow,pow_add]; ring
    _ ≤ _ := by
      rw [mul_assoc (width N^i),mul_assoc (width N^i)]
      exact mul_le_mul_of_nonneg_left (a.weighted n c h ζ) (pow_nonneg p.le _)

end Decay

end

/-! ## Integral frequency moments including the first derivative of the symbol -/

section
open Finset
variable {g : ℝ → ℝ} {f v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}
open TimeFourier
variable {U : ℝ → ℂ}
variable {M D η ζ W : ℝ} {p r ℓ : ℕ}

open TimeAlgebra

theorem Decay.integral_moment (a : Decay J B (C*TimeSynthesis.speed N) U) (n : 2≤N)
    (c : 1≤C) (h : i+49≤J) :
    Integrable (fun ζ => |ζ| ^ i * ‖U ζ‖) ∧
    (∫ ζ, |ζ| ^ i * ‖U ζ‖) ≤ width N ^ i * expense (i+1) C * B * (8*log N) := by
  have t : 1≤N := by linarith
  have b (ζ : ℝ) : |ζ| ^ i * ‖U ζ‖ ≤
      width N ^ i * expense (i+1) C * B * envelope 1 N ζ := by
    simpa only [zero_add,pow_zero,one_mul] using
      a.moments (r:=0) (i:=i) (k:=1) t c (by omega) ζ
  have d := (envelope_integrable n le_rfl).const_mul (width N ^ i * expense (i+1) C * B)
  have e : Continuous (fun ζ => |ζ| ^ i * ‖U ζ‖) :=
    (continuous_id.abs.pow _).mul a.cont.norm
  have l := d.mono' e.aestronglyMeasurable (Eventually.of_forall fun ζ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤|ζ| ^ i * ‖U ζ‖)]
    exact b ζ)
  refine ⟨l,(integral_mono l d b).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mass n le_rfl)
    (mul_nonneg (mul_nonneg (pow_nonneg (width_pos t).le _) (expense_pos c _).le) a.pos)

theorem Decay.integral_derivative (a : Decay J B (C*TimeSynthesis.speed N) U) (n : 2≤N)
    (c : 1≤C) (h : 50≤J) :
    (∫ ζ, |ζ| * ‖U ζ‖) ≤ width N * expense 2 C * B * (8*log N) := by
  simpa only [pow_one] using (a.integral_moment (i:=1) n c h).2

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.large_shift
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Decay.weighted
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Decay.moments
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Decay.integral_moment
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Decay.integral_derivative

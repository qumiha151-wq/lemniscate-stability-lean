import Migration.Carrier.HeatFourier.HeatMultiplier

/-! # Uniform weighted decay and inversion for all reflected heat modes -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace HeatFourier

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}

theorem denom (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (c : 1≤|s|) (ξ : ℝ) :
    |s| * r + |ξ| ≤ 3 * ‖pole s r α ξ‖ := by
  have u := (abs_sub_abs_le_abs_sub (s*r) α)
  rw [abs_of_nonneg a.1,abs_mul,abs_of_pos (zero_lt_one.trans_le b)] at u
  have v := Complex.abs_re_le_norm (pole s r α ξ)
  have w := Complex.abs_im_le_norm (pole s r α ξ)
  rw [pole_re] at v
  rw [pole_im,abs_neg] at w
  linarith [a.2,one_le_mul_of_one_le_of_one_le c b]

theorem denom_bound (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (c : 1≤|s|) (ξ : ℝ) :
    r + |ξ| ≤ 3 * ‖pole s r α ξ‖ :=
  (add_le_add_left (le_mul_of_one_le_left (zero_le_one.trans b) c) _).trans (denom a b c ξ)

theorem denom_ne (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (c : 1≤|s|) (ξ : ℝ) :
    pole s r α ξ ≠ 0 := by
  apply norm_pos_iff.mp
  linarith [abs_nonneg ξ,denom_bound a b c ξ]

theorem fraction_bound (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (c : 1≤|s|) (j : ℕ) (ξ : ℝ) :
    (r + |ξ|) * ‖fraction j s r α ξ‖ ≤ 3 * |s|^j * r^j := by
  have h := norm_pos_iff.mpr (denom_ne a b c ξ)
  rw [fraction,norm_div,norm_pow,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le b),mul_pow,
    ←mul_div_assoc,div_le_iff₀ h]
  apply (mul_le_mul_of_nonneg_right (denom_bound a b c ξ)
    (by have : 0<r := zero_lt_one.trans_le b; positivity : 0 ≤ |s|^j * r^j)).trans
  exact le_of_eq (by ring)

theorem node_abs (i : ℕ) : 1 ≤ |node i| :=
  (show 1 ≤ -(node i) by linarith [node_le i]).trans (neg_le_abs _)

end

/-! ## Pair the rational bound with the shifted derivative at every decay order -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}

theorem multiplier_bound (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (J j : ℕ) (ξ : ℝ) :
    (r + |ξ|) * ‖multiplier J j α r ξ‖ ≤ 3 * cost J j * r^j := by
  have p : 0 < r := by linarith
  rw [(explicit a b J j ξ).2]
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add le_rfl (norm_sum_le _ _))) (by positivity : 0≤r+|ξ|)).trans
  rw [cost,mul_add,mul_sum,mul_add,mul_sum,add_mul (3*1),sum_mul]
  apply add_le_add
  · simpa using fraction_bound a b (s:=1) (by simp) j ξ
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,
    mul_left_comm (r+|ξ|)]
  apply (mul_le_mul_of_nonneg_left (fraction_bound a b (node_abs i) j ξ) (abs_nonneg _)).trans
  exact le_of_eq (by ring)

def fee (J : ℕ) := 3 * ∑ j ∈ range (J+1), cost J j

theorem cost_le_fee (h : j≤J) : 3 * cost J j ≤ fee J :=
  mul_le_mul_of_nonneg_left
    (single_le_sum (f:=cost J) (fun _ _ => zero_le_one.trans (cost_ge _ _))
      (mem_range.mpr (show j < J+1 by omega))) (by norm_num)

theorem fee_pos (J : ℕ) : 0 < fee J :=
  lt_of_lt_of_le (mul_pos (by norm_num) (zero_lt_one.trans_le (cost_ge _ _)))
    (cost_le_fee (Nat.zero_le _))

theorem scaled (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (w : j+k≤J) (N ξ : ℝ) :
    scale N ξ ^ k * ((r + |ξ|) * ‖multiplier J j α r ξ‖) ≤
      scale N r ^ k * (fee J * r^j) := by
  have p : 0 < r := by linarith
  induction k generalizing j with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact (multiplier_bound a b J j ξ).trans
      (mul_le_mul_of_nonneg_right (cost_le_fee w) (by positivity))
  | succ k ih =>
    have h : |ξ| * ‖multiplier J j α r ξ‖ ≤ ‖multiplier J (j+1) α r ξ‖ := by
      apply (mul_le_mul_of_nonneg_right (shift_modulus ξ α) (norm_nonneg _)).trans
      rw [←norm_mul]
      exact le_of_eq (congrArg norm (step a b (by omega) ξ))
    have v := mul_le_mul_of_nonneg_left h
      (show 0 ≤ scale N ξ^k * (r+|ξ|) / N^2 from by have := scale_pos N ξ; positivity)
    have u := div_le_div_of_nonneg_right (ih (j:=j+1) (by omega)) (sq_nonneg N)
    rw [pow_succ,pow_succ (scale N r),show scale N ξ = 1+|ξ|/N^2 from rfl,
        show scale N r = 1+|r|/N^2 from rfl,abs_of_pos p]
    unfold scale at *
    rw [abs_of_pos p] at u
    have l := ih (j:=j) (by omega)
    rw [abs_of_pos p] at l
    linear_combination l + u + v

end

/-! ## Sharp dependence on the spatial rate and absolute Fourier inversion -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}

theorem decay (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (w : j+k≤J) (N ξ : ℝ) :
    ‖multiplier J j α r ξ‖ ≤ fee J * r^j * scale N r ^ k * envelope k N ξ := by
  have h := scale_pos N ξ
  rw [envelope,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  calc
    _ = scale N ξ ^ k * ((1+|ξ|) * ‖multiplier J j α r ξ‖) := by ring
    _ ≤ scale N ξ ^ k * ((r+|ξ|) * ‖multiplier J j α r ξ‖) := by gcongr
    _ ≤ _ := (scaled a b w N ξ).trans_eq (mul_comm _ _)

theorem low_decay (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (w : j+k≤J)
    (u : r≤N^2) (ξ : ℝ) :
    ‖multiplier J j α r ξ‖ ≤ fee J * 2^k * r^j * envelope k N ξ := by
  have h : 0<r := by linarith
  have p := fee_pos J
  have v := envelope_pos k N ξ
  have s := scale_pos N r
  have l : scale N r ≤ 2 := by
    unfold scale
    rw [abs_of_pos h]
    linarith [(div_le_one (h.trans_le u)).mpr u]
  apply (decay a b w N ξ).trans
  rw [mul_right_comm (fee J) (r^j)]
  gcongr

theorem recover (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (w : j<J) :
    Continuous (multiplier J j α r) ∧ Integrable (multiplier J j α r) ∧
    inverse (multiplier J j α r) = modeSignal J j α r := by
  have i := mode_integrable a b J j
  have c := transform_continuous i
  have v : Integrable (multiplier J j α r) :=
    ((envelope_integrable (N:=2) le_rfl (k:=1) le_rfl).const_mul
      (fee J * r^j * scale 2 r^1)).mono' c.aestronglyMeasurable
        (Eventually.of_forall (decay a b (j:=j) (k:=1) (J:=J) w 2))
  exact ⟨c,v,inverse_transform i v (mode_continuous w.le α r)⟩

end

end HeatFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.HeatFourier.denom
#print axioms MigrationGeometry.Carrier.HeatFourier.fraction_bound
#print axioms MigrationGeometry.Carrier.HeatFourier.multiplier_bound
#print axioms MigrationGeometry.Carrier.HeatFourier.scaled
#print axioms MigrationGeometry.Carrier.HeatFourier.low_decay
#print axioms MigrationGeometry.Carrier.HeatFourier.recover

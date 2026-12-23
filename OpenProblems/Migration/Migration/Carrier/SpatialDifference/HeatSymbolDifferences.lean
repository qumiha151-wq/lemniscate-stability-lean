import Migration.Carrier.SpatialDifference.DifferenceCalculus
import Migration.Carrier.HeatFourier.HeatSpectrum

/-! # Spatial differences of the exact heat multiplier at all orders and temporal frequencies -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SpatialDifference

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}

def freq (x : ℝ) (i : ℕ) := x + 2*i
def heatRate (x : ℝ) (i : ℕ) := freq x i ^ 2 - 1
def width (m : ℕ) := (m:ℝ)+2
def growth (m : ℕ) := ((2:ℝ)^m * width m)^2 + 1

theorem width_ge (m : ℕ) : 2 ≤ width m := by unfold width; simp
theorem growth_pos (m : ℕ) : 0<growth m := by unfold growth; positivity

theorem freq_ge (x : ℝ) (i : ℕ) : x ≤ freq x i := le_add_of_nonneg_right (by positivity)

theorem freq_bound (p : 2≤x) (w : i≤m) : freq x i ≤ width m * x := by
  have h : (i:ℝ) ≤ m := by exact_mod_cast w
  unfold freq width
  nlinarith

theorem heatRate_ge (p : 2≤x) (i : ℕ) : 1 ≤ heatRate x i := by
  unfold heatRate
  nlinarith [freq_ge x i]

theorem heatRate_sq (p : 2≤x) (i : ℕ) : x^2 ≤ 2 * heatRate x i := by
  unfold heatRate
  nlinarith [freq_ge x i]

theorem freq_jet (p : 2≤x) (m : ℕ) :
    Jet m x (width m*x) (fun i => (freq x i:ℂ)) := by
  have h (i : ℕ) (w : i≤m) : ‖(freq x i:ℂ)‖ ≤ width m*x := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [freq_ge x i])]
    exact freq_bound p w
  cases m with
  | zero => intro i j w; obtain rfl : j=0 := (by omega); exact h i w
  | succ m =>
    apply Jet.succ h
    have e : diff x (fun i => (freq x i:ℂ)) = fun _ => ((2*x:ℝ):ℂ) := by
      funext i
      simp only [diff,shift,freq]
      push_cast
      ring
    rw [e]
    apply (Jet.const _ _ _).mono
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (width_ge _) (by linarith)

theorem heatRate_jet (p : 2≤x) (m : ℕ) :
    Jet m x (growth m*x^2) (fun i => (heatRate x i:ℂ)) := by
  have h := ((freq_jet p m).pow 2).sub (Jet.const m x (1:ℂ))
  apply (h.mono ?_).congr
  · intro i _
    simp [heatRate]
  rw [norm_one,growth]
  nlinarith

end

/-! ## Both frequency scales in the reciprocal of a heat pole -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}

def poleCost (m : ℕ) := 6*growth m + 4
def poleSize (m : ℕ) (s x α ξ : ℝ) := |s| * (growth m*x^2) + ‖advance α ξ‖

theorem pole_jet (p : 2≤x) (m : ℕ) (s α ξ : ℝ) :
    Jet m x (poleSize m s x α ξ) (fun i => pole s (heatRate x i) α ξ) := by
  have d := ((heatRate_jet p m).scale (s:ℂ)).sub (Jet.const m x (advance α ξ))
  rw [Complex.norm_real,Real.norm_eq_abs] at d
  exact d

theorem pole_ratio (p : 2≤x) (c : 1≤|s|) (a : α∈Set.Icc (0:ℝ) (1/2)) (m i : ℕ) (ξ : ℝ) :
    poleSize m s x α ξ ≤ poleCost m * ‖pole s (heatRate x i) α ξ‖ := by
  have h := denom a (heatRate_ge p i) c ξ
  have z : |s| * heatRate x i ≤ 3*‖pole s (heatRate x i) α ξ‖ := by linarith [abs_nonneg ξ]
  have d : |s| * x^2 ≤ 6*‖pole s (heatRate x i) α ξ‖ := by
    linarith only [mul_le_mul_of_nonneg_left (heatRate_sq p i) (abs_nonneg s),z]
  have u : ‖advance α ξ‖ ≤ 4*‖pole s (heatRate x i) α ξ‖ := by
    have e := norm_sub_le ((s:ℂ)*heatRate x i) (pole s (heatRate x i) α ξ)
    rw [show (s:ℂ)*heatRate x i - pole s (heatRate x i) α ξ = advance α ξ by
      unfold pole; ring,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (heatRate_ge p i))] at e
    linarith
  unfold poleSize poleCost
  linarith only [u,mul_le_mul_of_nonneg_left d (growth_pos m).le]

theorem pole_inverse (p : 2≤x) (c : 1≤|s|) (a : α∈Set.Icc (0:ℝ) (1/2)) (m : ℕ) (ξ : ℝ) :
    Jet m x (invCost (poleCost m) m * (3/(1+|ξ|)))
      (fun i => (pole s (heatRate x i) α ξ)⁻¹) := by
  have z := zero_lt_one.trans_le c
  have v := growth_pos m
  have u : 0<x := by linarith
  apply (pole_jet p m s α ξ).inv (by unfold poleSize; positivity)
    (by unfold poleCost; positivity) (by positivity)
  · exact fun i _ => denom_ne a (heatRate_ge p i) c _
  · intro i _
    have r := norm_pos_iff.mpr (denom_ne a (heatRate_ge p i) c ξ)
    rw [norm_inv,←div_eq_mul_inv,div_le_iff₀ r]
    exact pole_ratio p c a m i ξ
  intro i _
  have r := norm_pos_iff.mpr (denom_ne a (heatRate_ge p i) c ξ)
  rw [norm_inv,←one_div,div_le_div_iff₀ r (by positivity)]
  linarith [denom_bound a (heatRate_ge p i) c ξ,heatRate_ge p i]

end

/-! ## All finite difference orders for the exact rational heat multiplier -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}

def partCost (m j : ℕ) (s : ℝ) :=
  2^m * (2^m * (|s| * growth m))^j * invCost (poleCost m) m * 3

def costSum (m J j : ℕ) :=
  partCost m j 1 + ∑ i∈Finset.range (J+1), |coeff J i| * partCost m j (node i)

def symbol (J j : ℕ) (α ξ x : ℝ) (i : ℕ) : ℂ := multiplier J j α (heatRate x i) ξ

theorem partCost_nonneg (m j : ℕ) (s : ℝ) : 0 ≤ partCost m j s := by
  have v := growth_pos m
  have h := zero_lt_one.trans_le (invCost_ge (by unfold poleCost; positivity : 0≤poleCost m) m)
  unfold partCost
  positivity

theorem costSum_nonneg (m J j : ℕ) : 0 ≤ costSum m J j :=
  add_nonneg (partCost_nonneg _ _ _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (partCost_nonneg _ _ _))

theorem part_jet (p : 2≤x) (c : 1≤|s|) (a : α∈Set.Icc (0:ℝ) (1/2)) (m j : ℕ) (ξ : ℝ) :
    Jet m x (partCost m j s * (x^(2*j)/(1+|ξ|)))
      (fun i => fraction j s (heatRate x i) α ξ) := by
  have h := (((heatRate_jet p m).scale (s:ℂ)).pow j).mul (pole_inverse p c a m ξ)
  apply (h.mono ?_).congr
  · intro i _
    simp only [Pi.mul_apply,Pi.pow_apply,fraction,div_eq_mul_inv]
  rw [Complex.norm_real,Real.norm_eq_abs,partCost,pow_mul]
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem symbol_jet (p : 2≤x) (a : α∈Set.Icc (0:ℝ) (1/2)) (m J j : ℕ) (ξ : ℝ) :
    Jet m x (costSum m J j * (x^(2*j)/(1+|ξ|))) (symbol J j α ξ x) := by
  have u := part_jet p (s:=1) (by simp) a m j ξ
  have v := Jet.sum (s:=Finset.range (J+1)) (fun i _ =>
    (part_jet p (node_abs i) a m j ξ).scale (coeff J i:ℂ))
  have h := u.sub v
  apply (h.mono ?_).congr
  · intro i _
    exact (explicit a (heatRate_ge p i) J j ξ).2.symm
  simp only [costSum,add_mul,Finset.sum_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact le_rfl

end

/-! ## Preserve the full time envelope by shifting the mode before differencing -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}

theorem high_scale (z : x^2 ≤ |ξ|) (α N : ℝ) :
    x^2 * scale N ξ ≤ ‖advance α ξ‖ * scale N (x^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (shift_modulus ξ α) (scale_pos N (x^2)).le)
  rw [scale,scale,abs_of_nonneg (sq_nonneg x),mul_add,mul_add,mul_one,mul_one]
  exact add_le_add z (le_of_eq (by ring))

theorem high_symbol (p : 2≤x) (a : α∈Set.Icc (0:ℝ) (1/2)) (v : k≤J) (z : x^2 ≤ |ξ|)
    (m : ℕ) (N : ℝ) :
    Jet m x (costSum m J k * (scale N (x^2)^k * envelope k N ξ)) (symbol J 0 α ξ x) := by
  have h := symbol_jet p a m J k ξ
  have u : 0<‖advance α ξ‖ := lt_of_lt_of_le (by nlinarith : 0<x^2)
    (z.trans (shift_modulus ξ α))
  have r : Jet m x (costSum m J k * (x^(2*k)/(1+|ξ|)))
      (fun i => advance α ξ ^ k * symbol J 0 α ξ x i) := by
    apply h.congr
    intro i _
    simpa only [symbol,Nat.zero_add] using (advance_power a (heatRate_ge p i)
      (j:=0) (k:=k) (J:=J) (by omega) ξ).symm
  apply r.divide _ (pow_ne_zero _ (norm_pos_iff.mp u))
  have d := pow_le_pow_left₀ (mul_nonneg (sq_nonneg x) (scale_pos N ξ).le)
    (high_scale z α N) k
  rw [mul_pow,mul_pow,←pow_mul] at d
  have b := scale_pos N ξ
  rw [norm_pow,envelope,mul_left_comm (‖advance α ξ‖^k)]
  apply mul_le_mul_of_nonneg_left _ (costSum_nonneg _ _ _)
  rw [←mul_assoc,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  apply (le_of_eq (show x^(2*k)*((1+|ξ|)*scale N ξ ^k) =
    x^(2*k)*scale N ξ ^ k*(1+|ξ|) by ring)).trans
  exact mul_le_mul_of_nonneg_right d (by positivity)

def symbolCost (m J k : ℕ) := 1 + costSum m J 0 + costSum m J k

theorem symbolCost_pos (m J k : ℕ) : 0 < symbolCost m J k :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
    (costSum_nonneg _ _ _)) (costSum_nonneg _ _ _)

theorem weighted_symbol (p : 2≤x) (a : α∈Set.Icc (0:ℝ) (1/2)) (v : k≤J)
    (m : ℕ) (N ξ : ℝ) :
    Jet m x (symbolCost m J k * (scale N (x^2)^k * envelope k N ξ)) (symbol J 0 α ξ x) := by
  have r := costSum_nonneg m J 0
  have s := costSum_nonneg m J k
  have b := scale_pos N (x^2)
  have h := envelope_pos k N ξ
  rcases le_total (x^2) |ξ| with z|z
  · exact (high_symbol p a v z m N).mono
      (mul_le_mul_of_nonneg_right (by unfold symbolCost; linarith) (by positivity))
  apply (symbol_jet p a m J 0 ξ).mono
  simp only [Nat.mul_zero,pow_zero]
  have e : scale N ξ ≤ scale N (x^2) := by
    rw [scale,scale,abs_of_nonneg (sq_nonneg x)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right z (sq_nonneg N))
  apply mul_le_mul (by unfold symbolCost; linarith) _ (by positivity) (symbolCost_pos _ _ _).le
  have t := scale_pos N ξ
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t.le e k) h.le)
  unfold envelope
  exact le_of_eq (by field_simp)

end

end SpatialDifference

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpatialDifference.freq_jet
#print axioms MigrationGeometry.Carrier.SpatialDifference.heatRate_jet
#print axioms MigrationGeometry.Carrier.SpatialDifference.pole_inverse
#print axioms MigrationGeometry.Carrier.SpatialDifference.part_jet
#print axioms MigrationGeometry.Carrier.SpatialDifference.symbol_jet
#print axioms MigrationGeometry.Carrier.SpatialDifference.high_symbol
#print axioms MigrationGeometry.Carrier.SpatialDifference.weighted_symbol

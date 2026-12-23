import Migration.Carrier.SpatialDifference.AngularSummation
import Migration.Carrier.HeatFourier.OddFields

/-! # Two spatial differences suffice for the normalized odd heat band -/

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
open SlowHeat
variable {F : ℝ → ℂ} {u d : ℝ}
namespace LocalOdd
variable {a : ℕ} {q t D M : ℝ}

def amplitude (a J : ℕ) (M α ξ x : ℝ) (i : ℕ) :=
  (freq x i:ℂ)^a * profile (freq x i/M) * symbol J 0 α ξ x i

def price (m a J k : ℕ) :=
  2^m * (2^m * (2^m * width m)^a * (smoothBound m * 4^m)) * (symbolCost m J k * 2^k)

theorem price_pos (m a J k : ℕ) : 0<price m a J k := by
  have z := symbolCost_pos m J k
  have u := smoothBound_pos m
  have p : 0<width m := by linarith [width_ge m]
  unfold price
  positivity

theorem raw (p : 2≤x) (n : 0<M) (b : x≤2*M) (c : 2*M≤N)
    (w : α∈Set.Icc (0:ℝ) (1/2)) (l : k≤J) (a m : ℕ) (ξ : ℝ) :
    Jet m x (price m a J k * envelope k N ξ * x^a) (amplitude a J M α ξ x) := by
  have u : 0<N := by linarith
  have v : scale N (x^2) ≤ 2 := by
    rw [scale,abs_of_nonneg (sq_nonneg x)]
    have z : x^2 ≤ N^2 := pow_le_pow_left₀ (by linarith) (b.trans c) _
    linarith [(div_le_one (by positivity : 0<N^2)).mpr z]
  have h := envelope_pos k N ξ
  have s := symbolCost_pos m J k
  have d := (weighted_symbol p w l m N ξ).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (scale_pos _ _).le v k) h.le) s.le)
  have g := (((freq_jet p m).pow a).mul (cutoff_jet p n b m)).mul d
  apply g.mono
  unfold price
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem translate (a J : ℕ) (M α ξ : ℝ) (i : ℕ) :
    (fun b => amplitude a J M α ξ 3 (i+b)) = amplitude a J M α ξ (freq 3 i) := by
  funext b
  have h : freq 3 (i+b) = freq (freq 3 i) b := by unfold freq; push_cast; ring
  simp only [amplitude,symbol,heatRate,h]

theorem stop (n : 0<m) (i : ℕ) (b : m-1 ≤ i) (a J : ℕ) (α ξ : ℝ) :
    amplitude a J m α ξ 3 i = 0 := by
  have u : (m:ℝ) ≤ i+1 := by exact_mod_cast (by omega : m ≤ i+1)
  have w : 2≤freq 3 i / m := by
    rw [le_div_iff₀ (by positivity),freq]
    linarith
  simp [amplitude,profile,cutoff_stop w]

end LocalOdd

end

/-! ## Two differences recover a single bandwidth factor off the turns -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}
open SlowHeat
variable {F : ℝ → ℂ} {u d : ℝ}
namespace LocalOdd
variable {a : ℕ} {q t D M : ℝ}
variable (n : 0<m) (c : 2*(m:ℝ)≤N) (w : α∈Set.Icc (0:ℝ) (1/2)) (l : k≤J) (p : a≤2)
include n c w l p

theorem difference (r : j≤2) (ξ : ℝ) (i : ℕ) :
    freq 3 i ^ j * ‖(diff 1)^[j] (amplitude a J m α ξ 3) i‖ ≤
      price 2 a J k * envelope k N ξ * (freq 3 i)^2 := by
  have v := price_pos 2 a J k
  have e := envelope_pos k N ξ
  have b : 2≤freq 3 i := by linarith [freq_ge 3 i]
  rcases le_or_gt (m-1) i with h|h
  · rw [zero_tail (fun i hi => stop n i hi a J α ξ) _ h,norm_zero,mul_zero]
    positivity
  have z : freq 3 i ≤ 2*m := by
    have u : (i:ℝ)+2 ≤ m := by exact_mod_cast (by omega : i+2≤m)
    unfold freq
    linarith
  have d := raw b (by positivity : (0:ℝ)<m) z c w l a 2 ξ
  rw [←translate a J m α ξ i] at d
  exact (translated_bound (by linarith : 0≤freq 3 i) d r).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) p) (by positivity))

theorem localized (ξ q u : ℝ) :
    (2*|sin q|)^2 * ‖∑ i∈Finset.range (m-1), ↑(cos (u+2*(i:ℝ)*q))*amplitude a J m α ξ 3 i‖ ≤
      37 * m * (price 2 a J k * envelope k N ξ) := by
  let R := price 2 a J k * envelope k N ξ
  have t : 0≤R := (mul_pos (price_pos _ _ _ _) (envelope_pos _ _ _)).le
  have g (j : ℕ) (z : j<2) : ‖(diff 1)^[j] (amplitude a J m α ξ 3) 0‖ ≤ R*9 := by
    have h := difference n c w l p z.le ξ 0
    rw [show freq 3 0=3 by simp [freq],show (3:ℝ)^2=9 by norm_num] at h
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans h
  have d (i : ℕ) (_ : i<m-1) : ‖(diff 1)^[2] (amplitude a J m α ξ 3) i‖ ≤ R := by
    have v := difference n c w l p (le_refl 2) ξ i
    rw [mul_comm _ (freq 3 i ^ 2)] at v
    exact le_of_mul_le_mul_left v (pow_pos (by linarith [freq_ge 3 i]) _)
  apply (finite_waves (fun i hi => stop n i hi a J α ξ) (by positivity) g d q u).trans
  have a₁ : (1:ℝ)≤m := by exact_mod_cast n
  have a₂ : ((m-1:ℕ):ℝ)≤m := by exact_mod_cast Nat.sub_le m 1
  change 2^2 * (R*9) + _ ≤ 37*m*R
  linarith only [mul_le_mul_of_nonneg_right a₁ t,mul_le_mul_of_nonneg_right a₂ t]

end LocalOdd

end

/-! ## Recover off-turn decay for the actual normalized density of the odd heat solution -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}
open HeatFourier TimeFourier
variable {s α N ξ : ℝ} {J : ℕ}
open SlowHeat
variable {F : ℝ → ℂ} {u d : ℝ}
namespace LocalOdd
variable {a : ℕ} {q t D M : ℝ}
open HeatFourier.Odd Finset
variable {θ e : ℝ} {G : ℝ → ℝ} {φ : ℕ → ℝ → ℝ}

def shape (a : ℕ) (θ : ℝ) (i : ℕ) (q : ℝ) := mode i ^ a * cos (mode i*q+θ)

theorem shapes :
    height = shape 0 (-(π/2)) ∧ Odd.slope = shape 1 0 ∧ bend = shape 2 (π/2) := by
  refine ⟨?_,?_,?_⟩ <;> funext i q
  · simp only [height,shape,pow_zero,one_mul,←sub_eq_add_neg,cos_sub_pi_div_two]
  · simp [Odd.slope,shape]
  · simp [bend,shape,cos_add_pi_div_two]

theorem erase_zero (n : 0<m) (f : ℕ → ℂ) :
    ∑ i∈(range m).erase 0, f i = ∑ i∈range (m-1), f (i+1) := by
  have h := sum_range_succ' f (m-1)
  rw [Nat.sub_add_cancel n] at h
  rw [sum_erase_eq_sub (mem_range.mpr n),h,add_sub_cancel_right]

theorem exact_density (n : 0<m) (a J : ℕ) (α D θ ξ q : ℝ) :
    density (smoothBand m n) J 0 α D (shape a θ) ξ q =
      ↑(D/(smoothBand m n).L) *
        ∑ i∈range (m-1), ↑(cos ((3*q+θ)+2*(i:ℝ)*q))*amplitude a J m α ξ 3 i := by
  rw [density,active]
  change (∑ i∈(range m).erase 0, _) = _
  rw [erase_zero n,mul_sum]
  apply sum_congr rfl
  intro i _
  have r : mode (i+1) = freq 3 i := by unfold mode freq; push_cast; ring
  have y : freq 3 i*q+θ = (3*q+θ)+2*i*q := by unfold freq; ring
  simp only [Odd.weight,show ∀ j, (smoothBand m n).a j = cutoff (mode j/m) from fun _ => rfl,
    shape,amplitude,profile,symbol,rate,r,heatRate,y,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem sharp (n : 0<m) (c : 2*(m:ℝ)≤N) (w : α∈Set.Icc (0:ℝ) (1/2)) (l : k≤J) (p : a≤2)
    (d : 0≤D) (θ ξ q : ℝ) :
    sin q ^ 2 * ‖density (smoothBand m n) J 0 α D (shape a θ) ξ q‖ ≤
      37 * price 2 a J k * (D/m) * envelope k N ξ := by
  have h := (smoothBand m n).L_pos
  have v := price_pos 2 a J k
  have b := envelope_pos k N ξ
  have j : (m:ℝ)^2/4 ≤ (smoothBand m n).L := (smoothBand m n).L_lower
  rw [exact_density n,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg d h.le)]
  have z := localized n c w l p ξ q (3*q+θ)
  rw [mul_pow,sq_abs] at z
  apply le_trans (b:= D/(4*(smoothBand m n).L) *
      (37 * m * (price 2 a J k * envelope k N ξ)))
  · apply le_trans _ (mul_le_mul_of_nonneg_left z (by positivity : 0≤D/(4*(smoothBand m n).L)))
    exact le_of_eq (by ring)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (show (m:ℝ)^2 ≤ 4*(smoothBand m n).L by
    linarith only [j]) (by positivity : 0≤37 * price 2 a J k * (D/m) * envelope k N ξ))
  exact le_of_eq (by field_simp)

end LocalOdd

end

end SpatialDifference

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpatialDifference.LocalOdd.raw
#print axioms MigrationGeometry.Carrier.SpatialDifference.LocalOdd.stop
#print axioms MigrationGeometry.Carrier.SpatialDifference.LocalOdd.localized
#print axioms MigrationGeometry.Carrier.SpatialDifference.LocalOdd.sharp
#print axioms MigrationGeometry.Carrier.SpatialDifference.LocalOdd.shapes

import Migration.Carrier.HeatFourier.Superposition

/-! # The global time Fourier bounds in (4.9) with a smooth slope quotient -/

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
namespace Odd
variable (B : Band) {D e q : ℝ} {φ : ℕ → ℝ → ℝ} {v : ℕ → ℝ}

def active := (range B.m).erase 0
def weight (D : ℝ) (i : ℕ) := D/B.L * B.a i
def transient (J j : ℕ) (D : ℝ) (φ : ℕ → ℝ → ℝ) (t q : ℝ) :=
  ∑ i ∈ active B, Reflection.jet J j (rate i) t * (weight B D i * φ i q)
def density (J j : ℕ) (α D : ℝ) (φ : ℕ → ℝ → ℝ) (ξ q : ℝ) :=
  ∑ i ∈ active B, multiplier J j α (rate i) ξ * ↑(weight B D i * φ i q)
def budget (J k : ℕ) := fee J * 2^k

theorem budget_pos (J k : ℕ) : 0 < budget J k :=
  mul_pos (fee_pos J) (by positivity)

theorem weight_nonneg (p : 0≤D) (i : ℕ) : 0 ≤ weight B D i :=
  mul_nonneg (div_nonneg p B.L_pos.le) (B.nonneg i)

theorem split (f : ℕ → ℝ) :
    f 0 + ∑ i∈active B, f i = ∑ i∈range B.m, f i :=
  add_sum_erase _ f (mem_range.mpr B.pos)

theorem rate_bounds (h : i ∈ active B) : 1 ≤ rate i ∧ rate i ≤ B.cap := by
  obtain ⟨z,w⟩ := mem_erase.mp h
  exact ⟨(by norm_num : (1:ℝ)≤8).trans (rate_gap (Nat.pos_of_ne_zero z)),rate_bound w⟩

theorem total (D : ℝ) :
    ∑ i∈range B.m, weight B D i * mode i = D := by
  apply Eq.trans _ (B.total_mass D)
  apply sum_congr rfl
  intro i _
  unfold weight Band.mass
  ring

theorem size (p : 0≤D) :
    (∑ i∈range B.m, weight B D i) ≤ 4*D/B.m := by
  have h := B.pos
  have u : 0≤D/B.L := div_nonneg p B.L_pos.le
  calc
    _ ≤ ∑ _i∈range B.m, D/B.L :=
      sum_le_sum fun i _ => mul_le_of_le_one_right u (B.le i)
    _ = D/B.L * B.m := by simp [mul_comm]
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ B.L_pos (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left B.L_lower p]

end Odd

end

/-! ## Uniform multipliers for the transient odd band and its temporal derivatives -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
namespace Odd
variable (B : Band) {D e q : ℝ} {φ : ℕ → ℝ → ℝ} {v : ℕ → ℝ}
variable {A : ℝ} (p : 0≤D) (a : α∈Set.Icc (0:ℝ) (1/2))
  (n : 2≤N) (u : B.cap ≤ N^2) (l : 1≤k) (w : j+k≤J)
include p a n u l w

theorem estimate (c : ∀ i, Continuous (φ i)) (b : ∀ i ∈ range B.m, ∀ q, |φ i q|≤v i)
    (z : (∑ i∈range B.m, weight B D i * v i) ≤ A) :
    Records k N α (budget J k * B.cap^j * A) (transient B J j D φ) (density B J j α D φ) := by
  let M := budget J k * B.cap^j
  have m := mul_pos (budget_pos J k) (pow_pos B.cap_pos j)
  have g (i : ℕ) (h : i∈active B) :
      Records k N α (M * (weight B D i * v i))
        (fun t q => Reflection.jet J j (rate i) t * (weight B D i * φ i q))
        (fun ξ q => multiplier J j α (rate i) ξ * ↑(weight B D i * φ i q)) := by
    obtain ⟨h₁,h₂⟩ := rate_bounds B h
    have d := low_mode a h₁ w l (h₂.trans u)
    have e : fee J * 2^k * rate i^j ≤ M := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rate_nonneg i) h₂ _) (budget_pos _ _).le
    apply (d.mono e).times (continuous_const.mul (c i))
    intro q
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (weight_nonneg B p i)]
    exact mul_le_mul_of_nonneg_left (b i (mem_erase.mp h).2 q) (weight_nonneg B p i)
  apply (Records.finite g n l).mono
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ m.le
  apply le_trans _ z
  rw [←split B]
  exact le_add_of_nonneg_left (mul_nonneg (weight_nonneg B p 0)
    ((abs_nonneg _).trans (b 0 (mem_range.mpr B.pos) 0)))

theorem estimate_slope (c : ∀ i, Continuous (φ i))
    (b : ∀ i ∈ range B.m, ∀ q, |φ i q| ≤ A * mode i) :
    Records k N α (budget J k * B.cap^j * (A*D))
      (transient B J j D φ) (density B J j α D φ) := by
  apply estimate B p a n u l w c b
  simp only [mul_left_comm (weight B D _) A,←mul_sum,total]
  exact le_rfl

end Odd

end

/-! ## A finite sine expansion for the slope quotient at every angle -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
namespace Odd

def height (i : ℕ) (q : ℝ) := sin (mode i*q)
def slope (i : ℕ) (q : ℝ) := mode i * cos (mode i*q)
def bend (i : ℕ) (q : ℝ) := -(mode i^2 * sin (mode i*q))
def quotient (i : ℕ) (q : ℝ) := -2 * ∑ j∈range i, sin (2*((j:ℝ)+1)*q)
def ratio (i : ℕ) (q : ℝ) := mode i * quotient i q

theorem quotient_eq (i : ℕ) (q : ℝ) :
    sin q * quotient i q = cos (mode i*q) - cos q := by
  induction i with
  | zero => simp [mode,quotient]
  | succ i ih =>
    have a := two_mul_sin_mul_sin (2*((i:ℝ)+1)*q) q
    rw [show 2*((i:ℝ)+1)*q-q=mode i*q by unfold mode; ring,
      show 2*((i:ℝ)+1)*q+q=mode (i+1)*q by unfold mode; push_cast; ring] at a
    unfold quotient at ih ⊢
    rw [sum_range_succ]
    linear_combination ih - a

theorem quotient_bound (i : ℕ) (q : ℝ) : |quotient i q| ≤ mode i := by
  rw [quotient,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (b:=2 * ∑ _j∈range i, (1:ℝ))
  · exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun _ _ => abs_sin_le_one _)) (by norm_num)
  simp [mode]

theorem ratio_smooth (i : ℕ) : ContDiff ℝ ∞ (ratio i) := by
  unfold ratio quotient
  apply ContDiff.mul contDiff_const
  apply ContDiff.mul contDiff_const
  exact ContDiff.sum fun _ _ => by fun_prop

theorem ratio_zero (i : ℕ) : ratio i 0 = 0 := by simp [ratio,quotient]

theorem ratio_eq (i : ℕ) (q : ℝ) :
    sin q * ratio i q = slope i q - mode i*cos q := by
  rw [ratio,slope,mul_left_comm,quotient_eq,mul_sub]

theorem ratio_size (i : ℕ) (q : ℝ) : |ratio i q| ≤ mode i^2 := by
  rw [ratio,abs_mul,abs_of_pos (mode_pos i),pow_two]
  exact mul_le_mul_of_nonneg_left (quotient_bound i q) (mode_pos i).le

end Odd

end

/-! ## Global estimates of (4.9) at every matched derivative order -/

section
open TimeFourier SlowHeat Finset
variable {J k j i : ℕ} {α N r s ξ t : ℝ}
namespace Odd
variable (B : Band) {D e q : ℝ} {φ : ℕ → ℝ → ℝ} {v : ℕ → ℝ}
variable {A : ℝ} (p : 0≤D) (a : α∈Set.Icc (0:ℝ) (1/2))
  (n : 2≤N) (u : B.cap ≤ N^2) (l : 1≤k) (w : j+k≤J)
include p a n u l w

theorem height_estimate :
    Records k N α (budget J k * B.cap^j * (4*D/B.m))
      (transient B J j D height) (density B J j α D height) := by
  apply estimate B (v:=fun _ => 1) p a n u l w
  · intro i; unfold height; fun_prop
  · exact fun _ _ _ => abs_sin_le_one _
  simpa using size B p

theorem slope_estimate :
    Records k N α (budget J k * B.cap^j * D)
      (transient B J j D slope) (density B J j α D slope) := by
  simpa only [one_mul] using estimate_slope B (φ:=slope) (A:=1) p a n u l w
    (fun i => by unfold slope; fun_prop) (fun i _ q => by
      rw [slope,abs_mul,abs_of_pos (mode_pos _),one_mul]
      exact mul_le_of_le_one_right (mode_pos _).le (abs_cos_le_one _))

theorem second_estimate (c : ∀ i, Continuous (φ i))
    (b : ∀ i q, |φ i q| ≤ mode i^2) :
    Records k N α (budget J k * B.cap^j * (2*B.m*D))
      (transient B J j D φ) (density B J j α D φ) := by
  apply estimate_slope B p a n u l w c
  intro i h q
  apply (b i q).trans
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (mode_bound h) (mode_pos _).le

theorem bend_estimate :
    Records k N α (budget J k * B.cap^j * (2*B.m*D))
      (transient B J j D bend) (density B J j α D bend) := by
  apply second_estimate B p a n u l w (fun i => by unfold bend; fun_prop)
  intro i q
  rw [bend,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one _)

theorem ratio_estimate :
    Records k N α (budget J k * B.cap^j * (2*B.m*D))
      (transient B J j D ratio) (density B J j α D ratio) :=
  second_estimate B p a n u l w (fun i => (ratio_smooth i).continuous) ratio_size

end Odd

end

end HeatFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.total
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.size
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.estimate_slope
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.ratio_eq
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.ratio_size
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.ratio_smooth
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.height_estimate
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.slope_estimate
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.bend_estimate
#print axioms MigrationGeometry.Carrier.HeatFourier.Odd.ratio_estimate

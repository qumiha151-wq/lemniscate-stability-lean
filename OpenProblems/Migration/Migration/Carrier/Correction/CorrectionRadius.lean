import Migration.Carrier.EvenHeat.PastEmbedding

/-! # Radius and derivative tolerances for (4.2) with arbitrary fixed logarithmic losses -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Correction

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}

def loss (p : ℕ) (N : ℝ) := (1 + log N)^p

theorem loss_ge (n : 1≤N) (p : ℕ) : 1≤loss p N :=
  one_le_pow₀ (le_add_of_nonneg_right (log_nonneg n))

theorem loss_pos (n : 1≤N) (p : ℕ) : 0<loss p N :=
  zero_lt_one.trans_le (loss_ge n p)

theorem absorb (b : 0<x) (c : 0<C) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, loss p N ≤ C*N^x := by
  have u := (isLittleO_log_rpow_rpow_atTop (p:ℝ) b).bound
    (show 0<C/2^p by positivity)
  filter_upwards [u,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with N h v n
  have r : 0<N := by linarith
  have a : 1≤log N := v
  simp only [rpow_natCast,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos r x),
    abs_of_nonneg (pow_nonneg (log_nonneg n) p)] at h
  apply (pow_le_pow_left₀ (by linarith : 0≤1+log N) (by linarith : 1+log N≤2*log N) p).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤2^p)).trans_eq
  field_simp

theorem absorb_gap (a : x<y) (c : 0<C) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, loss p N * N^x ≤ C * N^y := by
  filter_upwards [absorb (sub_pos.mpr a) c p,eventually_gt_atTop 0] with N h n
  rw [rpow_sub n,←mul_div_assoc,le_div_iff₀ (rpow_pos_of_pos n _)] at h
  exact h

theorem vanish (b : 0<x) (p : ℕ) :
    Tendsto (fun N => loss p N * N^(-x)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop (half_pos b))
  · filter_upwards [eventually_ge_atTop 1] with N n
    exact mul_nonneg (loss_ge n p |>.trans' zero_le_one) (rpow_pos_of_pos (by linarith) _).le
  filter_upwards [absorb_gap (show -x < -(x/2) by linarith) zero_lt_one p] with N h
  simpa only [one_mul] using h

end

/-! ## The radius, thickness, fast trace scale and target tolerance in (4.2) -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}

/-- The relative tolerance λ^(1/8) of (4.2). -/
def tol (N κ : ℝ) := N^(-(κ/8))
def radius (N κ : ℝ) := base N κ * tol N κ ^ 2

theorem tol_eq (n : 0<N) (κ : ℝ) : tol N κ = amplitude N κ ^ (1/8:ℝ) := by
  rw [amplitude,←rpow_mul n.le,tol]
  ring_nf

theorem tol_pos (n : 0<N) (κ : ℝ) : 0<tol N κ := rpow_pos_of_pos n _

theorem tol_small (n : 1≤N) (a : 0≤κ) : tol N κ ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos n (by linarith)

theorem radius_pos (n : 0<N) (κ : ℝ) : 0<radius N κ :=
  mul_pos (base_pos n κ) (pow_pos (tol_pos n κ) _)

theorem radius_eq (n : 0<N) (κ : ℝ) :
    radius N κ = N^(-1-(15/4)*κ) := by
  rw [radius,base,tol,pow_two,←rpow_add n,←rpow_add n]
  ring_nf

theorem radius_form (n : 0<N) (κ : ℝ) :
    radius N κ = base N κ * amplitude N κ ^ (1/4:ℝ) ∧
    radius N κ = amplitude N κ ^ (15/4:ℝ) / N := by
  constructor
  · rw [radius,tol,pow_two,←rpow_add n,amplitude,←rpow_mul n.le]
    ring_nf
  rw [radius_eq n,amplitude,←rpow_mul n.le]
  conv_rhs => rhs; rw [←rpow_one N]
  rw [←rpow_sub n]
  ring_nf

theorem radius_ge_fast (n : 1≤N) (a : admissible κ) :
    amplitude N κ/N^2 ≤ radius N κ := by
  have b := a.2
  have g := zero_lt_one.trans_le n
  rw [radius_eq g,amplitude,←rpow_natCast,←rpow_sub g]
  apply rpow_le_rpow_of_exponent_le n
  push_cast
  linarith

theorem thickness_size (n : 1≤N) (a : 0≤κ) :
    base N κ ≤ 1 ∧ N*base N κ ≤ 1 := by
  have p := zero_lt_one.trans_le n
  have u : base N κ ≤ N⁻¹ := by
    rw [←rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le n (by linarith : -1-(7/2)*κ ≤ -1)
  exact ⟨u.trans (inv_le_one_of_one_le₀ n), (mul_le_mul_of_nonneg_left u p.le).trans_eq
    (mul_inv_cancel₀ p.ne')⟩

theorem weighted_small (a : 0<κ) (p : ℕ) (C : ℝ) :
    Tendsto (fun N => C * loss p N * tol N κ) atTop (𝓝 0) := by
  simp only [tol,mul_assoc]
  simpa using (vanish (by linarith : 0<κ/8) p).const_mul C

end

/-! ## Closing both (4.2) orders and the uniform sheet margin despite logarithmic losses -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {N κ l x y C D M : ℝ} {p j m k J : ℕ} {F : Pulse.Family}

def low (C : ℝ) (p : ℕ) (N κ : ℝ) := C * loss p N * radius N κ
def high (C : ℝ) (p : ℕ) (N κ : ℝ) := (N+(base N κ)⁻¹) * low C p N κ

theorem low_eq (C : ℝ) (p : ℕ) (N κ : ℝ) :
    low C p N κ = (C * loss p N * tol N κ) * (base N κ * tol N κ) := by
  unfold low radius
  ring

theorem high_eq (b : 0<N) (C : ℝ) (p : ℕ) (κ : ℝ) :
    high C p N κ =
      (N * base N κ + 1) * (C * loss p N * tol N κ) * tol N κ := by
  have n := base_pos b κ
  rw [high,low_eq]
  field_simp

theorem low_le_high (n : 1≤N) (c : 0≤C) (p : ℕ) (κ : ℝ) :
    low C p N κ ≤ high C p N κ := by
  have h := zero_lt_one.trans_le n
  have i := base_pos h κ
  exact le_mul_of_one_le_left (mul_nonneg (mul_nonneg c (loss_pos n p).le) (radius_pos h κ).le)
    (le_add_of_le_of_nonneg n (by positivity))

structure Room (C : ℝ) (p : ℕ) (N κ : ℝ) : Prop where
  slope : low C p N κ ≤ base N κ/π
  small : 2*low C p N κ ≤ base N κ * tol N κ
  second : high C p N κ ≤ tol N κ

theorem room (a : 0<κ) (c : 0≤C) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, Room C p N κ := by
  have g := weighted_small a p C
  filter_upwards [g.eventually (ge_mem_nhds (show 0<1/π by positivity)),
    eventually_ge_atTop 1] with N u n
  have v : C * loss p N * tol N κ ≤ 1/π := u
  have s := zero_lt_one.trans_le n
  have w := base_pos s κ
  have t := tol_pos s κ
  have l := tol_small n a.le
  have i : C * loss p N * tol N κ ≤ 1/2 :=
    v.trans (one_div_le_one_div_of_le (by norm_num) two_le_pi)
  have r := loss_pos n p
  refine ⟨?_,?_,?_⟩
  · rw [low_eq,div_eq_inv_mul,←one_div]
    exact mul_le_mul v (mul_le_of_le_one_right w.le l) (by positivity) (by positivity)
  · rw [low_eq,←mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  · rw [high_eq s]
    apply mul_le_of_le_one_left t.le
    have d := (thickness_size n a.le).2
    exact (mul_le_mul (by linarith : N * base N κ + 1 ≤ 2) i (by positivity)
      (by norm_num)).trans (by norm_num)

end

end Correction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Correction.absorb_gap
#print axioms MigrationGeometry.Carrier.Correction.vanish
#print axioms MigrationGeometry.Carrier.Correction.radius_form
#print axioms MigrationGeometry.Carrier.Correction.radius_ge_fast
#print axioms MigrationGeometry.Carrier.Correction.weighted_small
#print axioms MigrationGeometry.Carrier.Correction.room

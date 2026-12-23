import Migration.Carrier.EvenHeat.EvenDifferenceBounds

/-! # Gain a power of the support width for all spatial jets away from both turns -/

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
open SlowHeat.Reflection TimeFourier
variable {J a : ℕ}
open HeatFourier Finset
variable {P : ℕ} {v : ℕ → ℝ → ℝ}
variable {B δ : ℝ} {G : ℝ → ℝ}
variable {ξ : ℝ}
namespace Off

def loss (m a : ℕ) := (2:ℝ)^m * 2^a + ∑' i, 1 / harmonic i^2

theorem loss_pos (m a : ℕ) : 0<loss m a :=
  add_pos_of_pos_of_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)

theorem cancellation {F : ℕ → ℂ} (h : Summable F) (r : 0≤A) (v : a+2≤m)
    (j : ∀ i, Jet m (harmonic i) (A*harmonic i^a) (fun y => F (i+y))) (q u : ℝ) :
    (2*|sin q|)^m * ‖∑' i, ↑(cos (u+2*(i:ℝ)*q))*F i‖ ≤ loss m a * A := by
  have b (l : ℕ) (w : l<m) : ‖(diff 1)^[l] F 0‖ ≤ A*2^a := by
    have d := translated_bound (harmonic_pos 0).le (j 0) w.le
    rw [show harmonic 0=2 by simp [harmonic_eq]] at d
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans d
  have g (i : ℕ) : ‖(diff 1)^[m] F i‖ ≤ A * (1/harmonic i^2) := by
    have t := translated_bound (harmonic_pos i).le (j i) le_rfl
    have z := harmonic_pos i
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos z a)
    rw [mul_comm _ A]
    apply le_trans _ t
    rw [mul_comm ‖_‖,←mul_assoc,←pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by linarith [harmonic_ge i]) v) (norm_nonneg _)
  apply (cosine_bound m h (by positivity : 0≤A*2^a) b q u).trans
  have z := (summable_iter h m).norm.tsum_le_tsum g (harmonic_series.mul_left A)
  rw [tsum_mul_left] at z
  unfold loss
  exact (add_le_add le_rfl z).trans_eq (by ring)

theorem density_sum (u : ℝ → ℝ) (J a : ℕ) (α ξ q : ℝ) :
    spectrum u J 0 α (angular a) ξ q =
      ∑' i, ↑(cos ((2*q+a*(π/2))+2*(i:ℝ)*q))*coeff u J a α ξ i := by
  unfold spectrum
  apply tsum_congr
  intro i
  have z : harmonic i*q+a*(π/2) = (2*q+a*(π/2))+2*i*q := by rw [harmonic_eq]; ring
  simp only [angular,z,Complex.ofReal_mul,Complex.ofReal_pow,coeff,coefC]
  ring

theorem weighted (h : Regular u) (d : DifferenceDecay u ρ A m P) (r : 0<ρ) (n : 2≤N)
    (b : 1≤ρ*N) (w : k≤J) (e : α∈Set.Icc (0:ℝ) (1/2)) (v : 2*k≤P) (p : a+2≤m)
    (ξ q : ℝ) :
    (2*|sin q|)^m * ‖spectrum u J 0 α (angular a) ξ q‖ ≤
      loss m a * (price m a J k * A * ρ * envelope k N ξ) := by
  have s := d.zero.nonneg r
  have z := price_pos m a J k
  have E := envelope_pos k N ξ
  rw [density_sum]
  exact cancellation (summable h a J α ξ e) (by positivity) p (fun i => jet d r n b w e v a i ξ)
    q _

end Off

end

/-! ## Continuous cutoff estimates in the weighted Fourier space -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier
variable {J a : ℕ}
open HeatFourier Finset
variable {P : ℕ} {v : ℕ → ℝ → ℝ}
variable {B δ : ℝ} {G : ℝ → ℝ}
variable {ξ : ℝ}
namespace Off

def constant (m a J k : ℕ) := loss m a * price m a J k

theorem constant_pos (m a J k : ℕ) : 0<constant m a J k := mul_pos (loss_pos _ _) (price_pos _ _ _ _)

def Away (G : ℝ → ℝ) (B : ℝ) (m : ℕ) := ∀ q, |G q|≤ B*(2*|sin q|)^m

theorem separated (y : 0<δ) (b : 0≤B) (v : ∀ q, |G q| ≤ B)
    (s : ∀ q, G q ≠ 0 → δ≤|sin q|) (m : ℕ) : Away G (B/(2*δ)^m) m := by
  intro q
  by_cases z : G q = 0
  · rw [z,abs_zero]; positivity
  apply (v q).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  gcongr
  exact s q z

theorem represent (h : Regular u) (d : DifferenceDecay u ρ A m P) (r : 0<ρ)
    (n : 2≤N) (b : 1≤ρ*N) (w : k≤J) (e : α∈Set.Icc (0:ℝ) (1/2)) (l : 1≤k)
    (v : a+2*k+2≤P) (p : a+2≤m) (c : Continuous G) (z : 0≤B) (y : Away G B m) :
    Records k N α (constant m a J k * A * ρ * B)
      (fun t q => field u J 0 a t q * G q)
      (fun ξ q => spectrum u J 0 α (angular a) ξ q * ↑(G q)) := by
  have f := d.zero.spatial r n b (j:=0) (a:=a) (by omega) (by omega : 0+k≤J) l e
  have g (q : ℝ) : |G q| ≤ B * 2^m := by
    apply (y q).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one q)) m) z
  have F := f.times c g
  refine ⟨F.cont,fun ξ q => ?_,F.exact_at⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (y q) (norm_nonneg _)).trans
  rw [mul_comm _ (B*_ ^m),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (weighted h d r n b w e (by omega) p ξ q) z).trans_eq
    (by unfold constant; ring)

def Local (u : ℝ → ℝ) (J k : ℕ) (α N R : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ a≤2, Records k N α (constant 4 a J k * R)
    (fun t q => field u J 0 a t q * G q)
    (fun ξ q => spectrum u J 0 α (angular a) ξ q * ↑(G q))

theorem local_all (h : Regular u) (d : DifferenceDecay u ρ A 4 (2*k+4)) (r : 0<ρ)
    (n : 2≤N) (b : 1≤ρ*N) (w : k≤J) (e : α∈Set.Icc (0:ℝ) (1/2)) (l : 1≤k)
    (c : Continuous G) (z : 0≤B) (y : Away G B 4) :
    Local u J k α N (A*ρ*B) G := by
  intro a p
  apply (represent h d r n b w e l (a:=a) (by omega) (by omega) c z y).mono
  exact le_of_eq (by ring)

end Off

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.Off.weighted
#print axioms MigrationGeometry.Carrier.EvenHeat.Off.cancellation
#print axioms MigrationGeometry.Carrier.EvenHeat.Off.represent
#print axioms MigrationGeometry.Carrier.EvenHeat.Off.local_all

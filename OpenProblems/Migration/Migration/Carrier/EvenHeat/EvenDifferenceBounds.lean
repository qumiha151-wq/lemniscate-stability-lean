import Migration.Carrier.EvenHeat.EvenGlobalSpectrum

/-! # Scaled differences of a full infinite heat spectrum at arbitrary angular width -/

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
def coefC (u : ℝ → ℝ) (i : ℕ) : ℂ := ↑(coef u i)

/-- Each adjacent difference brings one power of width and permits one extra power of decay. -/
def DifferenceDecay (u : ℝ → ℝ) (ρ A : ℝ) (m P : ℕ) :=
  ∀ j≤m, ∀ i, mesh ρ i^(P+j) * ‖(diff 1)^[j] (coefC u) i‖ ≤ A * ρ^(j+1)

theorem DifferenceDecay.zero (d : DifferenceDecay u ρ A m P) : Decay u ρ A P := by
  intro i
  simpa [coefC] using d 0 (Nat.zero_le _) i

theorem DifferenceDecay.jet (d : DifferenceDecay u ρ A m P) (r : 0<ρ) (i : ℕ) :
    Jet m (harmonic i) (A*ρ / mesh ρ i^P) (fun z => coefC u (i+z)) := by
  intro b j w
  have p := harmonic_pos i
  have c := mesh_pos r i
  rw [iter_step,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    iter_translate,le_div_iff₀ (by positivity)]
  have z : ρ*harmonic i ≤ mesh ρ (i+b) := by
    rw [mesh,harmonic_eq,harmonic_eq,Nat.cast_add]
    nlinarith [mul_nonneg r.le (Nat.cast_nonneg (α:=ℝ) b)]
  have v : mesh ρ i ≤ mesh ρ (i+b) := by
    unfold mesh
    rw [harmonic_eq,harmonic_eq,Nat.cast_add]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos r j)
  have h := d j (by omega) (i+b)
  rw [pow_add,pow_succ,mul_left_comm A] at h
  apply le_trans _ h
  rw [show ρ^j * (harmonic i^j * ‖(diff 1)^[j] (coefC u) (i+b)‖ * mesh ρ i ^ P) =
    mesh ρ i ^ P * (ρ*harmonic i)^j * ‖(diff 1)^[j] (coefC u) (i+b)‖ by
      rw [mul_pow]; ring]
  have := mesh_pos r (i+b)
  gcongr

theorem scale_sq_mesh (r : 0<ρ) (n : 2≤N) (b : 1≤ρ*N) (i : ℕ) :
    scale N (harmonic i^2) ≤ mesh ρ i ^ 2 := by
  have p : 0<N := by linarith
  have h := harmonic_pos i
  have v : harmonic i / N ≤ ρ*harmonic i := by
    rw [div_le_iff₀ p,mul_right_comm]
    exact le_mul_of_one_le_left h.le b
  rw [scale,abs_of_nonneg (sq_nonneg (harmonic i)),mesh,←div_pow]
  nlinarith [pow_le_pow_left₀ (by positivity : 0≤harmonic i/N) v 2,mul_pos r h]

end

/-! ## Local difference bounds for the full time density of an even heat profile -/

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

def coeff (u : ℝ → ℝ) (J a : ℕ) (α ξ : ℝ) (i : ℕ) :=
  (harmonic i:ℂ)^a * coefC u i * multiplier J 0 α (rate i) ξ

def price (m a J k : ℕ) := 2^m * (2^m * (2^m * width m)^a) * symbolCost m J k

theorem price_pos (m a J k : ℕ) : 0<price m a J k := by
  have v : 0<width m := by linarith [width_ge m]
  have b := symbolCost_pos m J k
  unfold price
  positivity

theorem freq_add (i b : ℕ) : harmonic (i+b) = freq (harmonic i) b := by
  unfold harmonic freq
  push_cast
  ring

theorem jet (d : DifferenceDecay u ρ A m P) (r : 0<ρ) (n : 2≤N) (b : 1≤ρ*N)
    (w : k≤J) (e : α∈Set.Icc (0:ℝ) (1/2)) (v : 2*k≤P) (a i : ℕ) (ξ : ℝ) :
    Jet m (harmonic i) (price m a J k * A * ρ * envelope k N ξ * harmonic i^a)
      (fun y => coeff u J a α ξ (i+y)) := by
  have h := harmonic_ge i
  have g := harmonic_pos i
  have R := mesh_pos r i
  have S := scale_pos N (harmonic i^2)
  have t := symbolCost_pos m J k
  have l := envelope_pos k N ξ
  have z : scale N (harmonic i^2)^k ≤ mesh ρ i^P := by
    apply (pow_le_pow_left₀ S.le (scale_sq_mesh r n b i) k).trans
    rw [←pow_mul]
    exact pow_le_pow_right₀ (mesh_ge r i) v
  have s := (weighted_symbol h e w m N ξ).mono (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right z l.le) t.le)
  have m₀ := (((freq_jet h m).pow a).mul (d.jet r i)).mul s
  apply (m₀.mono ?_).congr
  · intro y _
    simp only [Pi.mul_apply,Pi.pow_apply,coeff,symbol,
      show rate (i+y) = heatRate (harmonic i) y by
        change harmonic (i+y)^2-1=_
        rw [freq_add]; rfl,freq_add]
  unfold price
  apply le_of_eq
  simp only [mul_pow]
  field_simp

theorem summable (d : Regular u) (a J : ℕ) (α ξ : ℝ) (e : α∈Set.Icc (0:ℝ) (1/2)) :
    Summable (coeff u J a α ξ) := by
  apply ((d.rapid a).mul_right (3*cost J 0)).of_norm_bounded
  intro i
  have v := multiplier_bound e (rate_ge i) J 0 ξ
  rw [pow_zero,mul_one] at v
  have t := rate_ge i
  have h := harmonic_pos i
  simp only [coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h,coefC]
  exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (norm_nonneg _)
    (by linarith [abs_nonneg ξ] : 1≤rate i+|ξ|)).trans v) (by positivity)

end Off

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.DifferenceDecay.jet
#print axioms MigrationGeometry.Carrier.EvenHeat.Off.jet
#print axioms MigrationGeometry.Carrier.EvenHeat.Off.summable

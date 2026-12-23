import Migration.Carrier.EvenHeat.EvenTurns

/-! # Uniform Fourier estimates at every physical width, including both divided slopes -/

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

def mesh (ρ : ℝ) (i : ℕ) := 1 + ρ*harmonic i
def shell (ρ : ℝ) (i : ℕ) := ρ / mesh ρ i ^ 2

theorem mesh_ge (r : 0<ρ) (i : ℕ) : 1 ≤ mesh ρ i :=
  le_add_of_nonneg_right (mul_nonneg r.le (harmonic_pos _).le)

theorem mesh_pos (r : 0<ρ) (i : ℕ) : 0<mesh ρ i := zero_lt_one.trans_le (mesh_ge r i)

theorem shell_nonneg (r : 0<ρ) (i : ℕ) : 0≤shell ρ i := div_nonneg r.le (sq_nonneg _)

theorem shell_telescope (r : 0<ρ) (i : ℕ) :
    shell ρ i ≤ 1/(1+ρ*i) - 1/(1+ρ*((i:ℝ)+1)) := by
  have h : 1+ρ*((i:ℝ)+1) ≤ mesh ρ i := by
    rw [mesh,harmonic_eq]
    gcongr
    linarith
  have w : 1+ρ*i ≤ mesh ρ i := by linarith
  rw [shell,pow_two]
  apply le_trans (b:=ρ/((1+ρ*i)*(1+ρ*((i:ℝ)+1))))
  · have := mesh_pos r i
    gcongr
  exact le_of_eq (by field_simp; ring)

theorem shell_sum (r : 0<ρ) : Summable (shell ρ) ∧ (∑' i, shell ρ i) ≤ 1 := by
  let g (i : ℕ) := 1/(1+ρ*i)
  have b (n : ℕ) : ∑ i∈range n, shell ρ i ≤ 1 := by
    have e (i : ℕ) (_ : i ∈ range n) : shell ρ i ≤ g i - g (i+1) := by
      simpa only [g,Nat.cast_succ] using shell_telescope r i
    apply (sum_le_sum e).trans
    rw [sum_range_sub',show g 0 = 1 by simp [g]]
    exact sub_le_self _ (by unfold g; positivity)
  have v := summable_of_sum_range_le (shell_nonneg r) b
  exact ⟨v,v.tsum_le_of_sum_range_le b⟩

theorem scale_mesh (r : 0<ρ) (n : 2≤N) (l : 1≤ρ*N) (i : ℕ) :
    scale N (rate i) ≤ mesh ρ i ^ 2 := by
  have p : 0<N := by linarith
  have b := harmonic_pos i
  have d : harmonic i / N ≤ ρ * harmonic i := by
    rw [div_le_iff₀ p,mul_right_comm]
    exact le_mul_of_one_le_left b.le l
  rw [scale,abs_of_nonneg (zero_le_one.trans (rate_ge i)),mesh]
  have w := pow_le_pow_left₀ (by positivity : 0≤harmonic i / N) d 2
  rw [div_pow] at w
  nlinarith [div_le_div_of_nonneg_right (rate_le i) (sq_nonneg N),mul_pos r b]

end

/-! ## Conversion of spatial coefficient decay to a uniform time Fourier envelope -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier
variable {J a : ℕ}
open HeatFourier Finset
variable {P : ℕ} {v : ℕ → ℝ → ℝ}

/-- A coefficient bound at the physical angular width ρ. -/
def Decay (u : ℝ → ℝ) (ρ A : ℝ) (P : ℕ) :=
  ∀ i, mesh ρ i ^ P * |coef u i| ≤ A*ρ

theorem Decay.nonneg (d : Decay u ρ A P) (r : 0<ρ) : 0≤A :=
  nonneg_of_mul_nonneg_left ((mul_nonneg (pow_nonneg (mesh_pos r 0).le _) (abs_nonneg _)).trans
    (d 0)) r

theorem Decay.of_le (d : Decay u ρ A P) (r : 0<ρ) (l : j≤P) : Decay u ρ A j :=
  fun i => (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (mesh_ge r i) l)
    (abs_nonneg _)).trans (d i)

theorem spatial_price (r : 0<ρ) (j a i : ℕ) :
    ρ^(2*j+a) * (rate i ^ j * harmonic i ^ a) ≤ mesh ρ i ^ (2*j+a) := by
  have b := harmonic_pos i
  have z := zero_le_one.trans (rate_ge i)
  calc
    _ ≤ ρ^(2*j+a) * ((harmonic i ^ 2) ^ j * harmonic i ^ a) := by
      gcongr
      exact rate_le _
    _ = (ρ*harmonic i)^(2*j+a) := by rw [mul_pow,pow_add (harmonic i),pow_mul (harmonic i)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _

theorem Decay.single (d : Decay u ρ A P) (r : 0<ρ) (n : 2≤N) (b : 1≤ρ*N)
    (l : 2*j+a+2*k+2≤P) (J i : ℕ) :
    fee J * rate i^j * scale N (rate i)^k * (|coef u i| * harmonic i^a) ≤
      (fee J * (A / ρ^(2*j+a))) * shell ρ i := by
  have t := fee_pos J
  have z := mesh_pos r i
  have s := scale_pos N (rate i)
  have c := harmonic_pos i
  have v := zero_le_one.trans (rate_ge i)
  have e : scale N (rate i)^k ≤ mesh ρ i^(2*k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ s.le (scale_mesh r n b i) _
  rw [shell,←mul_div_assoc,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  have h := mul_le_mul (spatial_price r j a i) e (by positivity) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left ((d.of_le r l) i) t.le |>.trans_eq
    (show fee J * (A*ρ) = fee J*A*ρ by ring))
  rw [pow_add (mesh ρ i) (2*j+a+2*k) 2,pow_add (mesh ρ i) (2*j+a)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (abs_nonneg _)) t.le)
  exact le_of_eq (by ring)

end

/-! ## The temporal spectrum of every spatial jet and the divided slope at arbitrary width -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier
variable {J a : ℕ}
open HeatFourier Finset
variable {P : ℕ} {v : ℕ → ℝ → ℝ}

def signal (u : ℝ → ℝ) (J j : ℕ) (v : ℕ → ℝ → ℝ) (t q : ℝ) :=
  ∑' i, jet J j (rate i) t * (coef u i * v i q)

def spectrum (u : ℝ → ℝ) (J j : ℕ) (α : ℝ) (v : ℕ → ℝ → ℝ) (ξ q : ℝ) :=
  ∑' i, multiplier J j α (rate i) ξ * ↑(coef u i * v i q)

theorem Decay.represent (d : Decay u ρ A P) (r : 0<ρ) (n : 2≤N) (b : 1≤ρ*N)
    (l : 2*j+a+2*k+2≤P) (w : j+k≤J) (h : 1≤k) (e : α∈Set.Icc (0:ℝ) (1/2))
    (c : ∀ i, Continuous (v i)) (z : ∀ i q, |v i q| ≤ harmonic i ^ a) :
    Records k N α (fee J * (A / ρ^(2*j+a))) (signal u J j v) (spectrum u J j α v) := by
  let C := fee J * (A / ρ^(2*j+a))
  have p : 0≤C := mul_nonneg (fee_pos _).le (div_nonneg (d.nonneg r) (by positivity))
  have t (i : ℕ) :
      Records k N α (C * shell ρ i)
        (fun t q => jet J j (rate i) t * (coef u i * v i q))
        (fun ξ q => multiplier J j α (rate i) ξ * ↑(coef u i * v i q)) := by
    have u₀ := one_mode e (rate_ge i) w h N
    apply (u₀.times (g:=fun q => coef u i * v i q) (continuous_const.mul (c i)) _).mono
      (d.single r n b l J i)
    intro q
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (z i q) (abs_nonneg _)
  have m := shell_sum r
  apply (Records.series t (m.1.mul_left C) n h).mono
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right p m.2

theorem Decay.spatial (d : Decay u ρ A P) (r : 0<ρ) (n : 2≤N) (b : 1≤ρ*N)
    (l : 2*j+a+2*k+2≤P) (w : j+k≤J) (h : 1≤k) (e : α∈Set.Icc (0:ℝ) (1/2)) :
    Records k N α (fee J * (A / ρ^(2*j+a))) (field u J j a) (spectrum u J j α (angular a)) :=
  d.represent r n b l w h e (fun i => by unfold angular; fun_prop) (angular_bound a)

theorem Decay.quotient (d : Decay u ρ A P) (r : 0<ρ) (n : 2≤N) (b : 1≤ρ*N)
    (l : 2*j+2+2*k+2≤P) (w : j+k≤J) (h : 1≤k) (e : α∈Set.Icc (0:ℝ) (1/2)) :
    Records k N α (fee J * (A / ρ^(2*j+2))) (divided u J j) (spectrum u J j α quotient) :=
  d.represent r n b l w h e (fun i => (quotient_smooth i).continuous) quotient_bound

end

/-! ## All four global estimates in (4.10) from a single finite coefficient budget -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier
variable {J a : ℕ}
open HeatFourier Finset
variable {P : ℕ} {v : ℕ → ℝ → ℝ}

/-- Common type-zero estimate for an even input of size A at width ρ. -/
structure Global (u : ℝ → ℝ) (k J : ℕ) (α N ρ A : ℝ) : Prop where
  height : Records k N α A (field u J 0 0) (spectrum u J 0 α (angular 0))
  slope : Records k N α (A/ρ) (field u J 0 1) (spectrum u J 0 α (angular 1))
  second : Records k N α (A/ρ^2) (field u J 0 2) (spectrum u J 0 α (angular 2))
  ratio : Records k N α (A/ρ^2) (divided u J 0) (spectrum u J 0 α quotient)

theorem Decay.global (d : Decay u ρ A (2*k+4)) (r : 0<ρ) (n : 2≤N) (b : 1≤ρ*N)
    (w : k≤J) (h : 1≤k) (e : α∈Set.Icc (0:ℝ) (1/2)) :
    Global u k J α N ρ (fee J*A) := by
  have c : 0+k≤J := by omega
  have g (a : ℕ) (l : a≤2) := d.spatial r n b (a:=a) (by omega) c h e
  refine ⟨?_,?_,?_,?_⟩
  · simpa using g 0 (by omega)
  · simpa [mul_div_assoc] using g 1 (by omega)
  · simpa [mul_div_assoc] using g 2 le_rfl
  · simpa [mul_div_assoc] using d.quotient r n b (by omega) c h e

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.shell_sum
#print axioms MigrationGeometry.Carrier.EvenHeat.scale_mesh
#print axioms MigrationGeometry.Carrier.EvenHeat.Decay.single
#print axioms MigrationGeometry.Carrier.EvenHeat.Decay.spatial
#print axioms MigrationGeometry.Carrier.EvenHeat.Decay.quotient
#print axioms MigrationGeometry.Carrier.EvenHeat.Decay.global

import Migration.Carrier.EvenHeat.EvenEvolution

/-! # Angular symmetry and the continuous divided slope including both turning limits -/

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
open Finset

theorem field_even (u : ℝ → ℝ) (J j : ℕ) (t q : ℝ) :
    field u J j 0 t (-q) = field u J j 0 t q := by
  simp only [field,term,angular_zero,mul_neg,cos_neg]

theorem field_periodic (u : ℝ → ℝ) (J j a : ℕ) (t : ℝ) :
    Function.Periodic (field u J j a t) π := by
  intro q
  unfold field
  apply tsum_congr
  intro i
  rw [term,term,angular,angular,
    show harmonic i*(q+π)+a*(π/2) = harmonic i*q+a*(π/2)+((i+1:ℕ):ℝ)*(2*π)
      by rw [harmonic_eq]; push_cast; ring,cos_add_nat_mul_two_pi]

theorem field_mirror (u : ℝ → ℝ) (J j : ℕ) (t q : ℝ) :
    field u J j 0 t (π-q) = field u J j 0 t q := by
  rw [sub_eq_neg_add,(field_periodic _ _ _ _ _) (-q),field_even]

def quotient (i : ℕ) (q : ℝ) :=
  -(harmonic i * (2 * ∑ j∈range (i+1), cos (SlowHeat.mode j*q)))

theorem telescope (m : ℕ) (q : ℝ) :
    sin q * (2 * ∑ j∈range m, cos (SlowHeat.mode j*q)) = sin (2*m*q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have d := sin_sub_sin (2*((m:ℝ)+1)*q) (2*m*q)
    rw [show (2*((m:ℝ)+1)*q-2*m*q)/2=q by ring,
      show (2*((m:ℝ)+1)*q+2*m*q)/2=SlowHeat.mode m*q by unfold SlowHeat.mode; ring] at d
    rw [sum_range_succ,Nat.cast_succ]
    linear_combination ih - d

theorem quotient_eq (i : ℕ) (q : ℝ) : sin q * quotient i q = angular 1 i q := by
  rw [quotient,mul_neg,mul_left_comm,telescope,angular_first,harmonic_eq,Nat.cast_succ]

theorem quotient_bound (i : ℕ) (q : ℝ) : |quotient i q| ≤ harmonic i^2 := by
  rw [quotient,abs_neg,abs_mul,abs_mul,abs_of_pos (harmonic_pos i),
    abs_of_pos (by norm_num : (0:ℝ)<2),pow_two]
  apply mul_le_mul_of_nonneg_left _ (harmonic_pos _).le
  apply le_trans (b:=2*∑ _j∈range (i+1), (1:ℝ))
  · exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun _ _ => abs_cos_le_one _)) (by norm_num)
  simp [harmonic_eq]

theorem quotient_smooth (i : ℕ) : ContDiff ℝ ∞ (quotient i) := by
  unfold quotient
  apply ContDiff.neg
  apply ContDiff.mul contDiff_const
  apply ContDiff.mul contDiff_const
  exact ContDiff.sum fun _ _ => by fun_prop

theorem quotient_zero (i : ℕ) : quotient i 0 = -harmonic i^2 := by
  simp [quotient,harmonic_eq,pow_two]

end

/-! ## The continuous quotient has the exact second derivative limits at both turns -/

section
open SpatialDifference
variable {n : ℤ} {i j k m : ℕ} {q N t ρ x α A : ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}
open SlowHeat.Reflection TimeFourier
variable {J a : ℕ}

def divTerm (u : ℝ → ℝ) (J j i : ℕ) (t q : ℝ) :=
  jet J j (rate i) t * (coef u i * quotient i q)

def divided (u : ℝ → ℝ) (J j : ℕ) (t q : ℝ) := ∑' i, divTerm u J j i t q

theorem divTerm_bound (u : ℝ → ℝ) (J j i : ℕ) (t q : ℝ) :
    ‖divTerm u J j i t q‖ ≤ majorant u J j 2 i := by
  have h := term_le u J j 2 i t 0
  have b : angular 2 i 0 = -harmonic i^2 := by
    rw [angular_next 0,angular_zero,mul_zero,cos_zero,mul_one]
  rw [term,Real.norm_eq_abs,abs_mul,abs_mul,b,abs_neg,abs_of_nonneg (sq_nonneg (harmonic i))] at h
  rw [divTerm,Real.norm_eq_abs,abs_mul,abs_mul]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (quotient_bound i q) (abs_nonneg _)) (abs_nonneg _)) h

theorem divided_eq (u : ℝ → ℝ) (J j : ℕ) (t q : ℝ) :
    sin q * divided u J j t q = field u J j 1 t q := by
  rw [divided,←tsum_mul_left,field]
  apply tsum_congr
  intro i
  rw [divTerm,term,←quotient_eq]
  ring

theorem divided_tip (u : ℝ → ℝ) (J j : ℕ) (t : ℝ) :
    divided u J j t 0 = field u J j 2 t 0 := by
  rw [divided,field]
  apply tsum_congr
  intro i
  rw [divTerm,term,quotient_zero,angular_next 0,angular_zero,mul_zero,cos_zero,mul_one]

theorem divided_end (u : ℝ → ℝ) (J j : ℕ) (t : ℝ) :
    divided u J j t π = -field u J j 2 t π := by
  have b : ∀ i, quotient i π = harmonic i^2 := by
    intro i
    have z (j : ℕ) : cos (SlowHeat.mode j*π) = -1 := by
      rw [show SlowHeat.mode j*π=π+j*(2*π) by unfold SlowHeat.mode; ring,
        cos_add_nat_mul_two_pi,cos_pi]
    simp [quotient,z,harmonic_eq,pow_two]
    ring
  have c := field_periodic u J j 2 t 0
  rw [zero_add] at c
  rw [c,←divided_tip,divided,divided,←tsum_neg]
  apply tsum_congr
  intro i
  simp only [divTerm,b,quotient_zero,mul_neg,neg_neg]

theorem Regular.divided_continuous (d : Regular u) (h : j≤J) :
    Continuous (Function.uncurry (divided u J j)) := by
  apply continuous_tsum (f:=fun i => Function.uncurry (divTerm u J j i)) _ (d.major J j 2)
  · exact fun i z => divTerm_bound _ _ _ i z.1 z.2
  intro i
  have c := SlowHeat.Reflection.continuous h (rate i)
  have e := (quotient_smooth i).continuous
  unfold Function.uncurry divTerm
  fun_prop

end

end EvenHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.EvenHeat.field_mirror
#print axioms MigrationGeometry.Carrier.EvenHeat.quotient_eq
#print axioms MigrationGeometry.Carrier.EvenHeat.quotient_zero
#print axioms MigrationGeometry.Carrier.EvenHeat.Regular.divided_continuous
#print axioms MigrationGeometry.Carrier.EvenHeat.divided_tip
#print axioms MigrationGeometry.Carrier.EvenHeat.divided_end

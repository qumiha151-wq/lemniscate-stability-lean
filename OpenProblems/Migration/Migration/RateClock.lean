import Migration.EnergyInput

/-! Integral coefficients and uniform bounds for the polynomial time
derivative, with no division by the sine of the time phase. -/

noncomputable section
open scoped ComplexConjugate
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
set_option maxHeartbeats 1100000

def clockTwin (n : ℕ) : Series :=
  Finsupp.single ((n:ℤ),0) 1+Finsupp.single (-(n:ℤ),0) 1

theorem harmonic_two (n : ℕ) : scale 2 (harmonic n)=clockTwin n := by
  simp [scale,harmonic,clockTwin,twist_add,twist_single]

theorem clockTwin_box (n : ℕ) : Box n 0 (clockTwin n) :=
  (Box.single (by simp) (by simp) _).add (Box.single (by simp) (by simp) _)

theorem clockTwin_cost (n : ℕ) : mass (clockTwin n) ≤ 2 := by
  apply (mass_add ..).trans
  rw [mass_single,mass_single]
  norm_num

theorem clockTwin_valid (n : ℕ) : SelfConj (clockTwin n) ∧ IntegerRows (clockTwin n) := by
  have s (j : ℤ) : SelfConj (Finsupp.single (j,0) 1) := by
    rintro ⟨l,k⟩
    simp [mirror,Finsupp.single_apply,apply_ite (starRingEnd ℂ),eq_comm]
  have i (j : ℤ) : IntegerRows (Finsupp.single (j,0) 1) := by
    intro k
    rw [Finsupp.single_apply]
    split
    · exact ⟨1,0,by simp⟩
    · exact Integral.zero
  exact ⟨(s _).add (s _),(i _).add (i _)⟩

theorem clock_first : rateHarmonic 1=Finsupp.single (0,0) (2^44) := by
  rw [rateHarmonic]
  norm_num [width_dyadic]

theorem scale_scale (a b : ℂ) (p : Series) : scale a (scale b p)=scale (a*b) p := by
  apply Finsupp.ext
  intro k
  simp only [scale,twist_apply,mul_assoc]

theorem scale_one (p : Series) : scale 1 p = p := by
  apply Finsupp.ext
  intro k
  simp only [scale,twist_apply,one_mul]

theorem clock_more (n : ℕ) :
    rateHarmonic (n+2) = scale (2^44) (clockTwin (n+1)) +
       convolve (clockTwin 1) (rateHarmonic (n+1)) - rateHarmonic n := by
  have cov (p q : Series) : convolve (scale 2 p) q=scale 2 (convolve p q) := by
    simpa only [scale_one,mul_one] using scale_product p q 2 1
  rw [rateHarmonic,←harmonic_two,←harmonic_two,cov,scale_scale]
  norm_num [width_dyadic]

theorem clock_valid (n : ℕ) :
    SelfConj (rateHarmonic n) ∧ IntegerRows (rateHarmonic n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [rateHarmonic]
    exact ⟨by simp [SelfConj],fun _ => Integral.zero⟩
  | one =>
    rw [clock_first]
    constructor
    · rintro ⟨j,k⟩
      have h : (starRingEnd ℂ) 2=2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
      simp [mirror,Finsupp.single_apply,apply_ite (starRingEnd ℂ),eq_comm,h]
    · intro k
      rw [Finsupp.single_apply]
      split
      · exact ⟨2^44,0,by norm_num⟩
      · exact Integral.zero
  | more n ih it =>
    rw [clock_more,show (2:ℂ)^44=↑((2:ℤ)^44) by norm_num]
    exact ⟨(((clockTwin_valid _).1.scale_int _).add
      ((clockTwin_valid _).1.product it.1)).sub ih.1,
      (((clockTwin_valid _).2.scale_int _).add
      ((clockTwin_valid _).2.product it.2)).sub ih.2⟩

theorem clock_cost (n : ℕ) : mass (rateHarmonic n) ≤ 2^44*3^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [rateHarmonic,mass]
  | one => rw [clock_first,mass_single]; norm_num
  | more n a b =>
    rw [clock_more]
    have x : mass (scale (2^44) (clockTwin (n+1))) ≤ 2^44*2 := by
      apply (mass_scale ..).trans
      rw [norm_pow,Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (clockTwin_cost _) (by positivity)
    have y : mass (convolve (clockTwin 1) (rateHarmonic (n+1))) ≤ 2*(2^44*3^(n+1)) :=
      (mass_convolve ..).trans (mul_le_mul (clockTwin_cost 1) b (mass_nonneg _) (by norm_num))
    apply (mass_sub ..).trans
    apply (add_le_add ((mass_add ..).trans (add_le_add x y)) a).trans
    rw [pow_succ (3:ℝ) (n+1),pow_succ (3:ℝ) n]
    linarith only [one_le_pow₀ (show (1:ℝ)≤3 by norm_num) (n:=n)]

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.clock_cost

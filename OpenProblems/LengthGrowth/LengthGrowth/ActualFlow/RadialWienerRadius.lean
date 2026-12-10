import LengthGrowth.ActualFlow.RadialWienerSeries
import LengthGrowth.ActualFlow.RadialJetPolynomial

noncomputable section
namespace LengthGrowth.RadialWiener

/-- Exact absolute-coefficient majorant of the radial nonlinearity at 1/8. -/
def jetMajorant : ℚ :=
  ((jetTerms.map (fun e => (e.coefficient.natAbs : ℚ) * (1/8 : ℚ)^e.degree)).sum) /
    (2 * (1-1/8 : ℚ) * (1-2/8-2/8^2 : ℚ)^4)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem jet_majorant_lt_five : jetMajorant < 5 := by
  norm_num [jetMajorant,jetTerms,JetTerm.degree]

def basinRadius : ℝ := 1 / 4194304

private theorem square_four (n : ℕ) : ((n:ℝ)+2)^2 ≤ 4^(n+2) := by
  have cap (m : ℕ) : (m:ℝ) ≤ (2:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := m)]
  have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ (n+2:ℕ) by positivity) (cap (n+2)) 2
  have eq : ((2:ℝ)^(n+2))^2 = (4:ℝ)^(n+2) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  simpa only [Nat.cast_add,Nat.cast_ofNat,eq] using hp

private theorem weighted_power {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ basinRadius) (n : ℕ) :
    ((n:ℝ)+2)^2 * z^(n+1) ≤ (1024*z) * (1/8:ℝ)^(n+2) := by
  have hz' : 4*z ≤ 1/8 := by unfold basinRadius at hs; linarith
  have hp := pow_le_pow_left₀ (mul_nonneg (by norm_num) hz) hz' n
  rw [mul_pow] at hp
  have hu := mul_le_mul_of_nonneg_right (square_four n) (pow_nonneg hz (n+1))
  rw [pow_add (4:ℝ),pow_succ z] at hu
  rw [pow_add (1/8:ℝ),pow_succ z]
  norm_num at hu ⊢
  nlinarith [mul_le_mul_of_nonneg_right hp hz]

/-- Every nonnegative degree-by-degree majorant with the rational jet bound
at 1/8 is absorbable throughout the explicit initial radial-radius ball. -/
theorem explicit_absorption_radius (B : ℕ → ℝ) (pos : ∀ n, 0 ≤ B n)
    (s : Summable (fun n => B n * (1/8:ℝ)^(n+2)))
    (budget : (∑'n, B n * (1/8:ℝ)^(n+2)) ≤ (jetMajorant : ℝ))
    {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ basinRadius) :
    Summable (fun n => B n * ((n:ℝ)+2)^2 * z^(n+1)) ∧
    (∑'n, B n * ((n:ℝ)+2)^2 * z^(n+1)) ≤ 1/512 := by
  let f := fun n => B n * ((n:ℝ)+2)^2 * z^(n+1)
  let g := fun n => (1024*z) * (B n * (1/8:ℝ)^(n+2))
  have bound (n : ℕ) : f n ≤ g n := by
    dsimp [f,g]
    nlinarith [mul_le_mul_of_nonneg_left (weighted_power hz hs n) (pos n)]
  have sg : Summable g := s.mul_left _
  have sf : Summable f := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (pos n) (sq_nonneg _)) (pow_nonneg hz _)) bound sg
  refine ⟨sf,?_⟩
  have C := sf.tsum_le_tsum bound sg
  dsimp only [g] at C
  rw [tsum_mul_left] at C
  have Bcap : (∑' n, B n * (1 / 8 : ℝ)^(n+2)) ≤ 5 := budget.trans (by exact_mod_cast jet_majorant_lt_five.le)
  have total := C.trans (mul_le_mul_of_nonneg_left Bcap (mul_nonneg (by norm_num) hz))
  dsimp [basinRadius] at hs
  change (∑'n, f n) ≤ _
  linarith

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.explicit_absorption_radius

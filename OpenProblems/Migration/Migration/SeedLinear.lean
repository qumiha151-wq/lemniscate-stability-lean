import Migration.SeedComparison

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open ProjectedAngle
variable {q : ℝ → ℝ} {P : ℝ → ℂ} {a x : ℝ}

private theorem small_exp {z : ℂ} (hz : ‖z‖ ≤ 1/10^5) :
    ‖Complex.exp z-(1+z)‖ ≤ 1/10^9 := by
  have b := Complex.exp_bound' (x:=z) (n:=2) (by norm_num; linarith only [hz])
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  have e := pow_le_pow_left₀ (norm_nonneg _) hz 2
  apply b.trans
  linarith only [e,hz]

theorem Fits.linear (h : Fits q P) (ha : |a| ≤ 1/10^5) (hx : x ∈ Icc 0 period) :
    ‖seedDir q a x - (P x + (a:ℂ)*shift P x)‖ ≤ 1/10^6 := by
  let z : ℂ := -(a:ℂ)*(Real.sin x:ℂ)*Complex.I
  have hz : ‖z‖ ≤ 1/10^5 := by
    rw [show z= _ from rfl,norm_mul,Complex.norm_I,mul_one,norm_mul,norm_neg,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
      (by rwa [mul_one])
  have eq : seedDir q a x = direction (q x) * Complex.exp z := by
    unfold seedDir perturb direction z
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [eq,show P x+(a:ℂ)*shift P x=P x*(1+z) by unfold shift z;ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (direction (q x)*(1+z)) _).trans ?_
  rw [←mul_sub,←sub_mul,norm_mul,norm_mul,unit_direction,one_mul]
  have b : ‖1+z‖ ≤ 2 := (norm_add_le ..).trans (by rw [norm_one];linarith only [hz])
  exact (add_le_add (small_exp hz) (mul_le_mul (h.close hx) b (norm_nonneg _) (by norm_num))).trans
    (by norm_num)

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fits.linear

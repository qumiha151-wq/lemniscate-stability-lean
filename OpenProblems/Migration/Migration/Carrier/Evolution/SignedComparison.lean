import Migration.Carrier.Evolution.TimeOrientation

/-! # A signed exponential comparison solution has the sign of its eigenvalue branch -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν t s M : ℝ} {f : ℝ → ℂ}

theorem fade_left (d ν t : ℝ) : Continuous (fade d ν t) :=
  (fade_cont d ν).comp ((continuous_const (y := t)).prodMk continuous_id)

theorem control_positive (p : 0 ≤ ν) (d : ℝ) (f : ℝ → ℂ) (v : a ≤ t) :
    0 ≤ control d ν a b f t := by
  rw [control,start,if_pos p]
  exact intervalIntegral.integral_nonneg v
    fun _ _ => mul_nonneg (fade_pos ..).le (norm_nonneg _)

theorem control_negative (p : ¬0 ≤ ν) (d : ℝ) (f : ℝ → ℂ) (v : t ≤ b) :
    control d ν a b f t ≤ 0 := by
  rw [control,start,if_neg p,intervalIntegral.integral_symm,neg_nonpos]
  exact intervalIntegral.integral_nonneg v
    fun _ _ => mul_nonneg (fade_pos ..).le (norm_nonneg _)

theorem control_sign (d ν : ℝ) (f : ℝ → ℂ) (h : t ∈ Icc a b) :
    |ν| * |control d ν a b f t| = ν * control d ν a b f t := by
  rw [← abs_mul]
  apply abs_of_nonneg
  by_cases p : 0 ≤ ν
  · exact mul_nonneg p (control_positive p d f h.1)
  exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge p) (control_negative p d f h.2)

theorem control_boundary (d ν : ℝ) (f : ℝ → ℂ) (h : a ≤ b) :
    control d ν a b f a ≤ control d ν a b f b := by
  have v : control d ν a b f (start ν a b) = 0 := intervalIntegral.integral_same
  by_cases p : 0 ≤ ν
  · rw [show start ν a b = a by simp [start,p]] at v
    rw [v]
    exact control_positive p d f h
  rw [show start ν a b = b by simp [start,p]] at v
  rw [v]
  exact control_negative p d f h

theorem fade_deriv (d ν t s : ℝ) :
    HasDerivAt (fun u => fade d ν u s) (-d*ν*fade d ν t s) t := by
  apply ((((hasDerivAt_id' t).sub_const s).const_mul ν).const_mul (-d)).exp.congr_deriv
  unfold fade
  ring

theorem control_deriv (d ν a b : ℝ) (h : Continuous f) (t : ℝ) :
    HasDerivAt (control d ν a b f) (‖f t‖ - d*ν*control d ν a b f t) t := by
  let H := fun z : ℝ × ℝ => fade d ν z.1 z.2 * ‖f z.2‖
  have p : Continuous H := (fade_cont d ν).mul (h.norm.comp continuous_snd)
  have k (t s : ℝ) : HasDerivAt (fun u => H (u,s)) ((-d*ν) * H (t,s)) t := by
    unfold H
    rw [← mul_assoc]
    exact (fade_deriv d ν t s).mul_const ‖f s‖
  have v := triangle_deriv p (G := fun z => (-d*ν)*H z)
    (continuous_const.mul p) k (start ν a b) t
  apply v.congr_deriv
  rw [intervalIntegral.integral_const_mul]
  simp only [H,control,fade,sub_self,mul_zero,neg_zero,Real.exp_zero,one_mul,neg_mul]
  rw [sub_eq_add_neg]

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.control_sign
#print axioms MigrationGeometry.Carrier.Evolution.control_boundary
#print axioms MigrationGeometry.Carrier.Evolution.control_deriv

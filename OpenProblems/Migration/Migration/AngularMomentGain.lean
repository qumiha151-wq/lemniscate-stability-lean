import Migration.AngularWeightedProduct

noncomputable section
namespace MigrationGeometry.RestartDuhamel.Weighted
open Set

private theorem weight_step (n : ℤ) : 1+|(n:ℝ)|≤3*(1+fourthWeight n) := by
  have hn : 0<1+(n:ℝ)^2 := by positivity
  have fw : 0≤fourthWeight n := by unfold fourthWeight; positivity
  have square : (n:ℝ)^2-1≤fourthWeight n := (le_div_iff₀ hn).mpr (by nlinarith)
  nlinarith [sq_nonneg (|(n:ℝ)|-1/2),sq_abs (n:ℝ)]

private theorem modal_bound {h : ℝ} (hh : 0<h) (d : Data) (x : Spectrum h)
    (fixed : picard hh d x=x) (n : ℤ) :
    fourthWeight n*‖x n‖≤fourthWeight n*‖d n‖+‖angleRhs x n‖ := by
  have fw : 0≤fourthWeight n := by unfold fourthWeight; positivity
  have heatcap : ‖heat h d n‖≤‖d n‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖(Real.exp (-(t:ℝ)*(n:ℝ)^4):ℂ)*d n‖≤_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.property.1) (by positivity)))
  have eq : x n=heat h d n+(1+(n:ℝ)^2) • pathMode hh.le n (angleRhs x n) :=
    congrArg (fun z : Spectrum h => z n) fixed.symm
  have res := fourth_mode_gain hh (n:ℝ) (angleRhs x n)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at res
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) fw).trans
  rw [mul_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_assoc,
    show fourthWeight n*(1+(n:ℝ)^2)=(n:ℝ)^4 from div_mul_cancel₀ _ (by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left heatcap fw) res

theorem all_moments {h : ℝ} (hh : 0<h) (d : Data) (x : Spectrum h)
    (init : ∀ j, Summable (fun n => weight j n*‖d n‖)) (fixed : picard hh d x=x) :
    ∀ j, HasMoment j x := by
  intro j
  induction j with
  | zero => simpa [HasMoment,weight] using abs_summable x
  | succ j ih =>
    have rhs := ih.angle_rhs
    have data : Summable (fun n => weight j n*(fourthWeight n*‖d n‖)) := by
      apply Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg ..) (mul_nonneg
        (show 0≤fourthWeight n by unfold fourthWeight; positivity) (norm_nonneg _))) _ (init (j+2))
      intro n
      have f : fourthWeight n≤(1+|(n:ℝ)|)^2 := by
        have fn : fourthWeight n≤(n:ℝ)^2 := (div_le_iff₀ (show 0<1+(n:ℝ)^2 from by positivity)).mpr
          (by nlinarith [sq_nonneg (n:ℝ)])
        nlinarith [sq_abs (n:ℝ),abs_nonneg (n:ℝ)]
      calc
        _ ≤ weight j n*((1+|(n:ℝ)|)^2*‖d n‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f (norm_nonneg _)) (weight_nonneg ..)
        _ = _ := by rw [weight,weight,pow_add,mul_assoc]
    have all := (Summable.add (Summable.add ih data) rhs).mul_left 3
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (weight_nonneg ..) (norm_nonneg _)) _ all
    intro n
    have a := mul_le_mul_of_nonneg_right (weight_step n) (norm_nonneg (x n))
    have b := modal_bound hh d x fixed n
    change weight (j+1) n*‖x n‖≤3*(weight j n*‖x n‖+weight j n*(fourthWeight n*‖d n‖)+weight j n*‖angleRhs x n‖)
    have small : (1+|(n:ℝ)|)*‖x n‖≤3*(‖x n‖+fourthWeight n*‖d n‖+‖angleRhs x n‖) := by linarith
    calc
      _ = weight j n*((1+|(n:ℝ)|)*‖x n‖) := by rw [weight,weight,pow_succ,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left small (weight_nonneg j n)
      _ = _ := by ring

end MigrationGeometry.RestartDuhamel.Weighted
#print axioms MigrationGeometry.RestartDuhamel.Weighted.all_moments

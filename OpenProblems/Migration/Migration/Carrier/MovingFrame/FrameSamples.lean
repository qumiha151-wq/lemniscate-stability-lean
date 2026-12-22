import Migration.Carrier.MovingFrame.AbsoluteSeries

/-! # Spatial derivatives through the stored order give absolutely summable coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable (l : a ≤ b) (p r : ℕ) (f : ContinuousData a b) (e : Bool) (t : ℝ)

def atFreq (n : ℤ) := diffSymbol n ^ r * liftPath l (raw p (e,n) f) t

def val (x : ℝ) := series 0 (atFreq l p r f e t) x

theorem value_bound (h : r ≤ p) (n : ℤ) :
    ‖atFreq l p r f e t n‖ ≤ size (e,n)^p * ‖raw p (e,n) f‖ := by
  rw [atFreq,norm_mul,norm_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) (diff_bound _) _).trans
    (pow_le_pow_right₀ (wt_one n) h)) (liftPath_le l _ _) (norm_nonneg _)
    (pow_nonneg (size_pos _).le _)

theorem values_sum (h : r ≤ p) : Summable (fun n => ‖atFreq l p r f e t n‖) :=
  ((order_of_raw p f).summable.prod_factor e).of_nonneg_of_le (fun _ => norm_nonneg _)
    (value_bound l p r f e t h)

theorem val_cont (h : r ≤ p) : Continuous (val l p r f e t) :=
  absolute_cont (values_sum l p r f e t h)

theorem val_cycle (h : r ≤ p) : Cyclic (val l p r f e t) :=
  absolute_cycle (values_sum l p r f e t h)

theorem val_cf (h : r ≤ p) (u : Icc a b) (n : ℤ) :
    cf 0 (val l p r f e u) n = diffSymbol n ^ r * raw p (e,n) f u := by
  unfold val
  rw [absolute_cf (values_sum l p r f e u h),atFreq,liftPath_eq]

theorem val_joint (h : r ≤ p) :
    Continuous (Function.uncurry (val l p r f e)) := by
  unfold Function.uncurry val series
  refine continuous_tsum ?_ ((order_of_raw p f).summable.prod_factor e) ?_
  · intro n
    unfold atFreq
    exact (continuous_const.mul ((liftPath_cont l (raw p (e,n) f)).comp
      continuous_fst)).mul ((mode_cont 0 n).comp continuous_snd)
  intro n z
  rw [term_norm]
  exact value_bound l p r f e z.1 h n

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.val_joint
#print axioms MigrationGeometry.Carrier.MovingFrame.val_cf

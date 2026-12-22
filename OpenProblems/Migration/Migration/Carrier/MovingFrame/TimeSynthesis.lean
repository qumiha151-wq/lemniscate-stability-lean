import Migration.Carrier.MovingFrame.FrameDifferentiation

/-! # Interchange the absolute Fourier expansion and time integration up to a variable endpoint -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 65000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable (l : a ≤ b) (p r : ℕ) (f : ContinuousData a b) (e : Bool) (t : ℝ)

def coord (n : ℤ) := liftPath l (raw p (e,n) f) t

theorem val_base (x : ℝ) :
    HasSum (fun n => coord l p f e t n * Frequency.mode 0 n x)
      (val l p 0 f e t x) := by
  simpa only [atFreq,coord,pow_zero,one_mul] using val_sum l p 0 f e t (Nat.zero_le p) x

theorem val_base_sum : Summable (fun n => ‖coord l p f e t n‖) := by
  simpa only [atFreq,coord,pow_zero,one_mul] using values_sum l p 0 f e t (Nat.zero_le p)

theorem time_cont (x : ℝ) : Continuous (fun t => val l p 0 f e t x) :=
  (val_joint l p 0 f e (Nat.zero_le _)).comp (f:=fun t : ℝ => (t,x))
    (continuous_id.prodMk (continuous_const (y:=x)))

def integrated (t : Icc a b) (n : ℤ) := cumulative t (incl a b (raw p (e,n) f))

theorem time_sum (v : Icc a b) (x : ℝ) :
    HasSum (fun n => integrated p f e v n * Frequency.mode 0 n x)
      (∫ s in a..(v:ℝ), val l p 0 f e s x) := by
  let h := fun (n : ℤ) s => coord l p f e s n * Frequency.mode 0 n x
  have c (n) : Continuous (h n) := (liftPath_cont l (raw p (e,n) f)).mul continuous_const
  have u := (order_of_raw p f).summable.prod_factor e
  have z : HasSum (fun n => ∫ s in a..(v:ℝ), h n s)
      (∫ s in a..(v:ℝ), val l p 0 f e s x) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => size (e,n)^p * ‖raw p (e,n) f‖)
      (fun n => (c n).aestronglyMeasurable) (fun n => Eventually.of_forall fun s _ => by
        unfold h; rw [norm_mul,mode_norm,mul_one]
        exact (liftPath_le l _ _).trans
          (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (size_one _))))
      (Eventually.of_forall fun _ _ => u) intervalIntegrable_const
      (Eventually.of_forall fun s _ => val_base l p f e s x)
  apply z.congr_fun
  intro n
  unfold h coord integrated
  rw [intervalIntegral.integral_mul_const,cumulative_incl
    (fun t => (liftPath_eq l (raw p (e,n) f) t).symm)]

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.time_sum

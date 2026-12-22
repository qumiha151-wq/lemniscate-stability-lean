import Migration.Carrier.MovingFrame.TimeSynthesis

/-! # Read each coefficient back from an integrated identity in the original space variable -/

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

theorem read_time (v : Icc a b) (n : ℤ) :
    cf 0 (fun x => ∫ s in a..(v:ℝ), val l p 0 f e s x) n = integrated p f e v n := by
  have r : Summable fun k => ‖integrated p f e v k‖ := by
    have h := (time_sum l p f e v 0).summable.norm
    simpa only [norm_mul,mode_norm,mul_one] using h
  have w : (fun x => ∫ s in a..(v:ℝ), val l p 0 f e s x) =
      series 0 (integrated p f e v) := funext fun x => (time_sum l p f e v x).tsum_eq.symm
  rw [w,absolute_cf r]

theorem read_difference (v z : Icc a b) (n : ℤ) :
    cf 0 (fun x => val l p 0 f e v x - val l p 0 f e z x) n =
      raw p (e,n) f v - raw p (e,n) f z := by
  have u : (fun x => val l p 0 f e v x - val l p 0 f e z x) =
      fun x => val l p 0 f e v x + (-1:ℂ)*val l p 0 f e z x := by
    funext x
    rw [neg_one_mul,sub_eq_add_neg]
  have c : Continuous (fun x => (-1:ℂ)*val l p 0 f e z x) :=
    continuous_const.mul (val_cont l p 0 f e z (Nat.zero_le _))
  rw [u,cf_add 0 n (val_cont l p 0 f e v (Nat.zero_le _)) c,cf_const_mul,
    val_cf l p 0 f e (Nat.zero_le _),val_cf l p 0 f e (Nat.zero_le _)]
  simp [sub_eq_add_neg]

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.read_time
#print axioms MigrationGeometry.Carrier.MovingFrame.read_difference

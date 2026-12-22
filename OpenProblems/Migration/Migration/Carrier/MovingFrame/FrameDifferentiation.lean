import Migration.Carrier.MovingFrame.FrameSamples

/-! # The first two physical derivatives and uniqueness of the weighted input -/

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

theorem val_sum (h : r ≤ p) (x : ℝ) :
    HasSum (fun n => atFreq l p r f e t n * Frequency.mode 0 n x) (val l p r f e t x) :=
  absolute_series (values_sum l p r f e t h) x

theorem val_x (h : r+1 ≤ p) (x : ℝ) :
    HasDerivAt (val l p r f e t) (val l p (r+1) f e t x) x := by
  refine series_derivative
    (F:=fun n y => atFreq l p r f e t n * Frequency.mode 0 n y)
    (G:=fun n y => atFreq l p (r+1) f e t n * Frequency.mode 0 n y)
    (val_sum l p r f e t (by omega)) (val_sum l p (r+1) f e t h)
    ?_ (fun n => continuous_const.mul (mode_cont _ n))
    (fun n y => (term_norm ..).le) (values_sum l p (r+1) f e t h) x
  intro n y
  apply ((mode_deriv 0 n y).const_mul _).congr_deriv
  rw [diff_zero,atFreq,atFreq,pow_succ]
  ring

theorem val_eq (t : Icc a b) {p q : ℕ} {f g : ContinuousData a b}
    (u : ∀ e x, val l p 0 f e t x = val l q 0 g e t x) (i : Slot) :
    raw p i f t = raw q i g t := by
  have z := congrArg (fun y => cf 0 y i.2) (funext (u i.1))
  simp only [val_cf l _ _ _ _ (Nat.zero_le _),pow_zero,one_mul,Prod.mk.eta] at z
  exact z

theorem val_ext {p : ℕ} {f g : ContinuousData a b}
    (e : ∀ (t : Icc a b) j x, val l p 0 f j t x = val l p 0 g j t x) : f = g := by
  apply raw_ext p
  intro i
  ext t
  exact val_eq l t (e t) i

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.val_ext
#print axioms MigrationGeometry.Carrier.MovingFrame.val_x

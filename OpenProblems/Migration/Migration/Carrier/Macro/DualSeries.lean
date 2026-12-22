import Migration.Carrier.Macro.InteriorSeries

/-! # Reconstruct the dual components with reversed Fourier index -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution

variable {a b : ℝ} {A : Slot → Slot → Paths a b}
  {w v : Slot → Paths a b} {t : ℝ} (l : a ≤ b)

def samples (w : Slot → Paths a b) (e : Bool) (t : ℝ) (n : ℤ) :=
  liftPath l (w (e,-n)) t

def field (w : Slot → Paths a b) (e : Bool) (t : ℝ) := series 0 (samples l w e t)

theorem Spatial.slice (s : Spatial w) (e : Bool) (k : ℕ) :
    Summable fun n : ℤ => wt n^k * ‖w (e,-n)‖ := by
  have r := (s k).prod_factor e
  have y := (Equiv.neg ℤ).summable_iff.mpr r
  simpa only [Function.comp_def,Equiv.neg_apply,size,wt_neg] using y

theorem Spatial.total (s : Spatial w) (e : Bool) :
    Summable fun n : ℤ => ‖w (e,-n)‖ := by simpa using s.slice e 0

theorem Spatial.fast (s : Spatial w) (e : Bool) (t : ℝ) : Fast (samples l w e t) := by
  refine ⟨fun _ => norm_nonneg _,fun k => (s.slice e k).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (wt_pos n).le _) (norm_nonneg _)) ?_⟩
  exact fun n => mul_le_mul_of_nonneg_left (liftPath_le l _ _) (pow_nonneg (wt_pos _).le _)

theorem Spatial.field_cont (s : Spatial w) (e : Bool) :
    Continuous (Function.uncurry (field l w e)) := by
  unfold Function.uncurry field series samples
  refine continuous_tsum ?_ (s.total e) ?_
  · exact fun n => ((liftPath_cont l (w (e,-n))).comp continuous_fst).mul
      ((mode_cont 0 n).comp continuous_snd)
  intro n z
  rw [norm_mul,mode_norm,mul_one]
  exact liftPath_le l _ _

theorem Spatial.field_cycle (s : Spatial w) (e : Bool) (t : ℝ) :
    Function.Periodic (field l w e t) (2*π) := by
  intro x
  simpa only [field,Frequency.phase,tone_zero,one_mul] using (s.fast l e t).twist 0 x

theorem Spatial.field_cf (s : Spatial w) (e : Bool) (t : ℝ) :
    cf 0 (field l w e t) = samples l w e t := (s.fast l e t).coeff 0

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Spatial.field_cf
#print axioms MigrationGeometry.Carrier.Macro.Spatial.field_cont

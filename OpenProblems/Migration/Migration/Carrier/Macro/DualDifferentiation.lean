import Migration.Carrier.Macro.DualSeries

/-! # Spatial and time differentiations of the same component series -/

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

def dxPath (w : Slot → Paths a b) (i : Slot) := (-(i.2:ℂ)*Complex.I) • w i

theorem Spatial.dx (s : Spatial w) : Spatial (dxPath w) := by
  intro k
  apply (s (k+1)).of_nonneg_of_le (fun i => mul_nonneg
    (pow_nonneg (size_pos i).le _) (norm_nonneg _))
  intro i
  rw [dxPath,norm_smul,norm_mul,Complex.norm_I,mul_one,norm_neg,Complex.norm_intCast,
    pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)) (pow_nonneg (size_pos _).le _)

theorem samples_dx (w : Slot → Paths a b) (e : Bool) (t : ℝ) :
    samples l (dxPath w) e t = nextCoeff 0 (samples l w e t) := by
  funext n
  simp [samples,dxPath,liftPath,nextCoeff,symbol]

theorem Spatial.field_x (s : Spatial w) (e : Bool) (t x : ℝ) :
    HasDerivAt (field l w e t) (field l (dxPath w) e t x) x := by
  rw [field,field,samples_dx]
  exact (s.fast l e t).derivative (by simp) x

def Varies (w v : Slot → Paths a b) :=
  ∀ i t, t ∈ Ioo a b → HasDerivAt (liftPath l (w i)) (liftPath l (v i) t) t

theorem Varies.dx (h : Varies l w v) : Varies l (dxPath w) (dxPath v) :=
  fun i t ht => (h i t ht).const_mul _

theorem Varies.field_t (h : Varies l w v) (s : Spatial w) (q : Spatial v)
    (e : Bool) (ht : t ∈ Ioo a b) (x : ℝ) :
    HasDerivAt (fun z => field l w e z x) (field l v e t x) t := by
  refine interior_series (F:=fun n z => samples l w e z n * Frequency.mode 0 n x)
    (G:=fun n z => samples l v e z n * Frequency.mode 0 n x)
    (fun z => (s.fast l e z).sum 0 x) (fun z => (q.fast l e z).sum 0 x)
    (fun n z hz => (h (e,-n) z hz).mul_const _)
    (fun n => (liftPath_cont l (v (e,-n))).mul continuous_const) ?_ (q.total e) t ht
  intro n z
  rw [norm_mul,mode_norm,mul_one]
  exact liftPath_le l _ _

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Spatial.field_x
#print axioms MigrationGeometry.Carrier.Macro.Varies.field_t

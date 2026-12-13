import Migration.LocalOneVariable
import Migration.LocalCubic
import Migration.LocalDifferential
import Migration.LocalTangent

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace LocalRate


def dcS (p : Series) : Series := p.filter (fun z => z.2.1 == 0)

theorem cont_x (p : Series) (y : ℝ) : Continuous (val p y) := val_x_cont p y

theorem mean_mode (k : ℤ) (c : ℂ) :
    meanX (fun x => c * direction ((k:ℝ)*x)) = if k=0 then c else 0 := by
  have eq : (fun x => c * direction ((k:ℝ)*x)) = factor {k} (fun _ => c) := by
    funext x
    simp [factor]
  rw [eq,factor_mean]
  simp [eq_comm]

theorem val_dcS (p : Series) (y : ℝ) : val (dcS p) y 0 = meanX (val p y) := by
  induction p with
  | nil => simp [dcS,val,meanX]
  | cons z p ih =>
    let a := z.2.2*(y:ℂ)^z.1
    have ct : Continuous (fun x => a * direction ((z.2.1:ℝ)*x)) := by
      unfold direction
      fun_prop
    have split : meanX (val (z :: p) y) =
        (if z.2.1=0 then a else 0) + meanX (val p y) := by
      rw [← mean_mode]
      unfold meanX
      simp_rw [val_cons]
      rw [intervalIntegral.integral_add (ct.intervalIntegrable ..)
        ((cont_x p y).intervalIntegrable ..),add_div]
    rw [split,← ih]
    by_cases hz : z.2.1 = 0
    · simp [dcS,hz,val_cons,direction,a]
    · simp [dcS,hz]

def realVal (p : Series) (y x : ℝ) := (val p y x).re

theorem real_cont (p : Series) (y : ℝ) : Continuous (realVal p y) :=
  Complex.continuous_re.comp (cont_x p y)

theorem dc_real (p : Series) (y : ℝ) :
    (val (dcS p) y 0).re = average (realVal p y) := by
  rw [val_dcS,average,meanX,Complex.div_ofReal_re]
  exact congrArg (fun r : ℝ => r/period)
    (Complex.reCLM.intervalIntegral_comp_comm (μ:=volume) (a:=(0:ℝ)) (b:=period)
      ((cont_x p y).intervalIntegrable ..)).symm

theorem dc_product (p W : Series) (y : ℝ) :
    (val (imagS (dcS (prodS (reS p) W))) y 0).re =
      average (fun x => realVal p y x * (val W y x).im) := by
  rw [val_imagS,val_dcS,← meanX_im_product (real_cont p y) (cont_x W y)]
  congr 2
  funext x
  rw [val_prodS,val_reS]
  rfl

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.cont_x
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.mean_mode
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_dcS
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.real_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.dc_real
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.dc_product

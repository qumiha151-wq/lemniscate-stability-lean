import Migration.LocalMean
import Migration.LocalGather
import Migration.LocalEstimate

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
open GeometricRate
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def residual (q W : Series) (D : Series → Series) : Series :=
  diffS (D W) (prodS (times (reS (D q)) Complex.I) W)

structure TangentTest (q W : Series) : Prop where
  space : mass (gather (residual q W dx)) ≤ tol
  time : mass (gather (traceS (residual q W dy))) ≤ tol
  anchor : |realVal q 0 0| ≤ 4
  base : ‖val W 0 0 - taylorDir 32 (realVal q 0 0)‖ + 1/10^15 ≤ tol

private theorem val_residual (q W : Series) (D : Series → Series) (y x : ℝ) :
    val (residual q W D) y x =
      val (D W) y x - (realVal (D q) y x:ℂ)*Complex.I*val W y x := by
  rw [residual,val_diffS,val_prodS,val_times,val_reS,realVal,mul_comm Complex.I]

variable {q W : Series}

/-- At the spatial origin the time residual needs only the trace.
The Taylor test is imposed at the midpoint of the time interval. -/
theorem TangentTest.start (h : TangentTest q W) {y : ℝ} (hy : |y| ≤ 1) :
    ‖val W y 0 - direction (realVal q y 0)‖ ≤ tol+tol := by
  have dq (t : ℝ) : HasDerivAt (fun u => realVal q u 0) (realVal (dy q) t 0) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (val_dy q t 0)
  refine time_start (q:=fun u => realVal q u 0) (W:=fun u => val W u 0) 32
    (fun t => (dq t).differentiableAt) (fun t => (val_dy W t 0).differentiableAt)
    ?_ ?_ y (abs_le.mp hy)
  · exact (add_le_add le_rfl (taylor_tail_32 h.anchor)).trans h.base
  intro t ht
  have d := (val_control (traceS (residual q W dy)) (abs_le.mpr ht) 0).trans h.time
  rw [val_traceS,val_residual] at d
  rw [(dq t).deriv,(val_dy W t 0).deriv]
  exact d

theorem TangentTest.err (h : TangentTest q W) {y : ℝ} (hy : |y| ≤ 1) (x : ℝ) :
    ‖deriv (val W y) x - ((deriv (realVal q y) x:ℝ):ℂ)*Complex.I*val W y x‖ ≤ tol := by
  have dq : HasDerivAt (realVal q y) (realVal (dx q) y x) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (val_dx q y x)
  rw [dq.deriv,(val_dx W y x).deriv,← val_residual]
  exact (val_control (residual q W dx) hy x).trans h.space

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.TangentTest.start
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.TangentTest.err

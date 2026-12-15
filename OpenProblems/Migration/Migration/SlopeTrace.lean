import Migration.SlopeSlice

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable (D : Panel) (K T : ℝ)

/-- Scaled curvature observed at a fixed time, from a variable launch. -/
def traceAt (v x : ℝ) : ℝ :=
  D.factorAt v T K * curvature (D.atCountdown v T) x

theorem traceAt_cont : Continuous (Function.uncurry (D.traceAt K T)) := by
  have cm := D.measureAt_cont.comp
    ((continuous_fst (X:=ℝ) (Y:=ℝ)).prodMk (continuous_const (y:=T)))
  have cj := D.orbit_curvature_cont.comp
    ((continuous_fst.prodMk ((D.st.continuous.comp continuous_fst).sub
      (continuous_const (y:=T)))).prodMk continuous_snd)
  exact (cm.div_const (period*K)).mul cj

theorem Joins.trace_eq {P Q : Panel} (h : P.Joins Q) (r t : ℝ) :
    P.traceAt r t P.S = Q.traceAt r t 0 := by
  funext x
  rw [traceAt,traceAt,factorAt,factorAt,h.measure_eq,atCountdown,atCountdown,
    h.time,h.orbit_eq _ (le_max_right _ _)]

theorem traceAt_family {l b : ℝ} (C : SmoothPeriodicImmersion (Ioo l b))
    (eq : C.position = observed D.run.B (fun s => D.t s-T)) {v : ℝ}
    (age : T < D.t v)
    (un : ∀ x, speed (C.position v) x = speed (C.position v) 0) :
    D.traceAt K T v = fun x => speed (C.position v) 0/K * curvature (C.position v) x := by
  have same : D.atCountdown v T = C.position v := by
    rw [atCountdown,max_eq_left (sub_nonneg.mpr age.le),eq]
    rfl
  have m : D.measureAt v T = period * speed (C.position v) 0 := by
    apply constant_measure
    change ∀ x, speed (D.atCountdown v T) x = _
    rw [same]
    exact un
  funext x
  rw [traceAt,same,factorAt,m,mul_div_mul_left _ _ period_pos.ne']

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.traceAt_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Joins.trace_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.traceAt_family

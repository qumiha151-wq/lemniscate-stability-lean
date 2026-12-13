import Migration.FluxFinal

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


namespace Panel

open Evolution HeightWeight

variable (P : Panel)

/-- T is the physical time still to run after a common observation.
The max extends this function continuously to all pairs of parameters. -/
def measureAt (a T : ℝ) : ℝ := moment 0 (P.orbit a (max (P.t a-T) 0))

theorem measureAt_eq (a : ℝ) {T : ℝ} (h : T ≤ P.t a) :
    P.measureAt a T = moment 0 (P.orbit a (P.t a-T)) := by
  rw [measureAt,max_eq_left (sub_nonneg.mpr h)]

theorem measureAt_cont : Continuous (Function.uncurry P.measureAt) := by
  have c := speed_of_representation (X:=P.orbit) P.run.data.phase P.run.data.scale
    P.run.data.pos P.run.data.periodic_phase P.run.data.periodic_curve P.run.data.velocity
    (fun a => (P.run.flows.orbits a).realize)
  let u := fun z : (ℝ × ℝ) × ℝ => (z.1.1,max (P.t z.1.1-z.1.2) 0,z.2)
  have cu : Continuous u := continuous_fst.fst.prodMk
    ((((P.st.continuous.comp continuous_fst.fst).sub continuous_fst.snd).max
      continuous_const).prodMk continuous_snd)
  have g : Continuous (speedFamily P.orbit ∘ u) :=
    c.comp_continuous cu (fun z => ⟨mem_univ _,mem_Ici.mpr (le_max_right (P.t z.1.1-z.1.2) 0),mem_univ _⟩)
  have q := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun (z : ℝ × ℝ) x => speed (P.orbit z.1 (max (P.t z.1-z.2) 0)) x)
    g 0 period
  apply q.congr
  intro z
  simp [Function.uncurry,measureAt,moment]

theorem measure_interval {a b T : ℝ} (h : ∀ s ∈ Icc a b, T ≤ P.t s) :
    ContinuousOn (fun v => moment 0 (P.orbit v (P.t v-T))) (Icc a b) :=
  (P.measureAt_cont.comp (continuous_id.prodMk (continuous_const (y:=T)))).continuousOn.congr
    (fun v hv => (P.measureAt_eq v (h v hv)).symm)

theorem Joins.orbit_eq {P Q : Panel} (h : P.Joins Q) (u : ℝ) (hu : 0 ≤ u) :
    P.orbit P.S u = Q.orbit 0 u := by
  have he := P.same P.final_mem
  have hz := Q.same Q.start
  have pos : P.Y P.S = Q.Y 0 := by
    funext x
    simp only [Y,rawCurve,centreDir,h.phase,h.radius,h.anchor]
  exact P.run.data.join Q.run.data P.run.flows Q.run.flows
    (by rw [Function.comp_apply,Function.comp_apply,he,hz,h.radius])
    (by rw [Function.comp_apply,Function.comp_apply,he,hz,h.phase])
    (by rw [Function.comp_apply,Function.comp_apply,he,hz,pos]) hu

theorem Joins.measure_eq {P Q : Panel} (h : P.Joins Q) (T : ℝ) :
    P.measureAt P.S T = Q.measureAt 0 T := by
  rw [measureAt,measureAt,h.time,h.orbit_eq _ (le_max_right _ _)]

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.measureAt_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.measureAt_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.measure_interval
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Joins.orbit_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Joins.measure_eq

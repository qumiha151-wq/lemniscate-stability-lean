import Migration.LabelRun
import Migration.LabelInitial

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
open Evolution

/-- The joins compare only the raw launch data and elapsed time. -/
structure Joins (P Q : Panel) : Prop where
  radius : P.ρ P.S = Q.ρ 0
  phase : P.f P.S = Q.f 0
  anchor : P.b P.S = Q.b 0
  time : P.t P.S = Q.t 0

theorem Joins.agree {P Q : Panel} (h : P.Joins Q) : P.seen P.S = Q.seen 0 := by
  have he := P.same P.final_mem
  have hz := Q.same Q.start
  have pos : P.Y P.S = Q.Y 0 := by
    funext x
    simp only [Y,rawCurve,centreDir,h.phase,h.radius,h.anchor]
  unfold seen orbit
  rw [h.time]
  exact P.run.data.join Q.run.data P.run.flows Q.run.flows
    (by rw [Function.comp_apply,Function.comp_apply,he,hz,h.radius])
    (by rw [Function.comp_apply,Function.comp_apply,he,hz,h.phase])
    (by rw [Function.comp_apply,Function.comp_apply,he,hz,pos]) Q.t0

theorem first (P : Panel) (t0 : P.t 0 = 0) (length : P.ρ 0 ≤ 19/2)
    (height : ∀ x, (P.Y 0 x).im ≤ -(7/1000)) :
    Continuous (P.seen 0) ∧ 0 ≤ P.run.r 0 ∧ (∀ x, speed (P.seen 0) x = P.run.r 0) ∧
    period * P.run.r 0 ≤ 60 ∧ ∀ x, (P.seen 0 x).im ≤ -(7/1000) := by
  have hz := P.same P.start
  have start : P.seen 0 = (P.Y ∘ P.run.χ) 0 ∘ P.run.L 0 := by
    rw [seen,t0,P.launch_position P.start,Function.comp_apply,hz]
  rw [start]
  refine ⟨continuous_iff_continuousAt.mpr fun x => (P.run.data.velocity 0 x).continuousAt, (P.run.data.pos 0).le,
    P.run.data.equal_speed 0,length_budget ((P.run.data.radius_le 0).trans ?_),?_⟩
  · rwa [Function.comp_apply,hz]
  · intro x
    simp only [Function.comp_apply,hz]
    exact height _

open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open ExactInitial

theorem last (P : Panel) (sc : P.ρ P.S = 8) (an : P.b P.S = curve 0)
    (ph : P.f P.S = rawInitial) :
    CompleteOrbit (curve ∘ label) launchRadius phase (P.orbit P.S) (P.run.A P.S) := by
  have he := P.same P.final_mem
  have raw : (P.f ∘ P.run.χ) P.S = rawInitial := by rwa [Function.comp_apply,he]
  have bas : (P.Y ∘ P.run.χ) P.S 0 = curve 0 := by
    rw [Function.comp_apply,he,Y,(raw_properties P.sf P.sr P.sb P.pf).2.2.1,an]
  obtain ⟨curve_eq,r_eq,l_eq,p_eq⟩ := frame_initial P.run.data bas
    (by rwa [Function.comp_apply,he]) (centreDir_initial raw) raw
  rw [← curve_eq,← l_eq,← r_eq,← p_eq]
  exact P.run.flows.orbits P.S

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Joins.agree
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.first
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.last

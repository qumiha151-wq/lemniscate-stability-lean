import Migration.AssemblyEnds
import Migration.AssemblyChain

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {x y : Boundary}

/-- Move from an arbitrary partition proof of the certified intervals
to the analytic reference curve, including the two true end conditions. -/
theorem assemble (h : Chain 0 454 x y) (e : Endpoints x y) {a : ℝ} (g : Seed.Root a) :
    Nonempty (Witness a) := by
  obtain ⟨f,u,l,r,t⟩ := h.obtain_pieces g
  have b := t 0 (by decide)
  have d := t 453 le_rfl
  refine ⟨⟨fun i => (u i).p,fun i => (u i).r,fun i => (u i).z,fun i => (u i).b,
    fun i hi => (t i hi).duration,?_,?_,?_,fun i hi => (t i hi).checked,
    ?_,?_,?_,?_,?_,?_⟩⟩
  · exact d.start.trans (by rw [show 453+1=454 from rfl,r];exact e.start a)
  · intro i hi
    refine (t i hi.le).start.trans ?_
    rw [correction,if_neg hi.ne]
    exact (t (i+1) hi).finish.symm
  · change (∫ z in (0:ℝ)..period, ((u 0).p.f 0 z + Real.pi/2 - Target.wave z)^2) ≤ _
    rw [b.finish,l]
    exact e.target
  · exact d.r1.trans (by rw [show 453+1=454 from rfl,r];exact e.rs)
  · intro i hi
    exact (t i hi.le).r1.trans (t (i+1) hi).r0.symm
  · exact b.r0.le.trans (by rw [l];exact e.re)
  · exact le_trans (by rw [show 453+1=454 from rfl,r];exact e.zs) d.z1.ge
  · intro i hi
    exact ((t (i+1) hi).z0.trans (t i hi.le).z1.symm).le
  · exact b.z0.le.trans (by rw [l];exact e.ze)

theorem crossing (h : Chain 0 454 x y) (e : Endpoints x y) :
    ∃ a, Seed.Root a ∧ ∃ T, 0 < T ∧ ∃ B A, Seed.Orbit a B A ∧
      (∀ z, 1/100 ≤ (B.position 0 z).im) ∧ ∀ z, (B.position T z).im < -(1/1000) :=
  Bounds.sufficient (fun _ g => assemble h e g)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.assemble
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.crossing

import Migration.QuarterReferenceData
import Migration.QuarterNativeFixed
import Migration.QuarterPhysicalClock
import Migration.QuarterOriginalLabels

/-! Free elastic motion from the actual closed reference, in its original labels. -/

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
set_option maxHeartbeats 1600000

def θ (z : Spectrum width) := nativePhase width_pos z
def metric (z : Spectrum width) := radiusFromPhase launchRadius (θ z)
def physicalTime (z : Spectrum width) := ∫ t in 0..width, (metric z t)^4

theorem Tracked.native {z : Spectrum width} (tr : Tracked z) :
    θ z 0=phase ∧ metric z 0=launchRadius ∧ Continuous (metric z) ∧
    (∀ t, 0<metric z t) ∧ SmoothNative 0 width (metric z) (θ z) ∧
      Continuous (fun t => (metric z t:ℂ)*velocity (θ z t) 0) :=
  native_from_fixed width_pos phase phase_periodic phase_smooth
    (by linarith only [initial_speed] : 0 < launchRadius) z tr.fixed

/-- The inverse clock and the derivative in uniform labels tie the reconstructed
physical solution to the very same spectrum satisfying the archive estimates. -/
structure PhysicalRun (z : Spectrum width) (clock : ℝ → ℝ)
    (X : ℝ → ℝ → ℂ) (A : ℝ → ℝ → ℝ) : Prop where
  tracked : Tracked z
  motion : ElasticSlab curve (physicalTime z) X A
  continuous : Continuous clock
  first : clock 0=0
  last : clock (physicalTime z)=width
  data : ∀ t ∈ Icc 0 (physicalTime z),
    clock t ∈ Icc 0 width ∧ (∫ s in 0..clock t, (metric z s)^4) = t ∧
    ∀ x, HasDerivAt (X t ∘ label) (density (metric z) (θ z) (clock t) x) x

theorem Tracked.physical {z : Spectrum width} (tr : Tracked z) :
    ∃ clock X A, PhysicalRun z clock X A := by
  obtain ⟨p₀,r₀,rc,rp,native,base⟩ := tr.native
  obtain ⟨onto,sm,pos,shift⟩ := label_regular
  have per : Function.Periodic (curve ∘ label) PhysicalModes.period := by
    intro x
    simp only [Function.comp_apply,shift]
    exact ExactInitial.periodic _
  have v (x : ℝ) : HasDerivAt (curve ∘ label) (density (metric z) (θ z) 0 x) x := by
    rw [density,r₀,p₀]
    exact initial_tangent x
  obtain ⟨clock,Y,B,mot,cc,cs,ce,data⟩ :=
    slab_from_native per width_pos rc rp native base v
  obtain ⟨X,A,slab,eq⟩ := slab_original_labels onto sm pos shift mot
  refine ⟨clock,X,A,tr,slab,cc,cs,ce,?_⟩
  intro t ht
  rw [eq]
  exact data t ht

theorem actual_first_slab : ∃ z clock X A, PhysicalRun z clock X A := by
  obtain ⟨z,tr⟩ := actual_spectrum
  exact ⟨z,tr.physical⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.actual_first_slab

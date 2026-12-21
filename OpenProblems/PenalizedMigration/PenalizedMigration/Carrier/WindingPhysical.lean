import PenalizedMigration.Carrier.WindingGeometry

/-! # Recover a purely normal physical flow while retaining its clock and all intermediate slices -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

namespace Family

theorem physical (p : Family h m θ A M) (hh : 0 < h) (i : ∃ n : ℤ, m = (n:ℝ))
    (b : ℂ) {r : ℝ} (hr : 0 < r) (a : ℝ)
    (closed : Function.Periodic (Charge.plane b r (A a) (M a) 0) period) :
    ∃ T X c Z, ClockPath h T (scaleR r (A a) (M a)) c ∧
      Labels h Z (fun t => tangential (A a t) (M a t)) ∧
      Physical T (M a 0 / r^2) X ∧ X 0 = Charge.plane b r (A a) (M a) 0 ∧
      ∀ t, X t = Charge.plane b r (A a) (M a) (c t) ∘ Z (c t) := by
  let Y := Charge.plane b r (A a) (M a)
  obtain ⟨T,c,q⟩ := clock_path hh (p.scale_cont r a) (scale_pos hr _ _) (p.radius_open r a)
  obtain ⟨Z,z⟩ := p.coordinates hh a
  refine ⟨T,fun t => riding Y Z (c t),c,Z,q,z,(p.normalized_plane i b hr a closed).physical z q
    (p.radius_up_to_boundary hh r a) (p.plane_up_to_boundary hh b r a),?_,fun _ => rfl⟩
  funext x
  simp only [q.start,riding,Function.comp_apply,z.start,Y]

end Family

theorem shorten {T S lam : ℝ} {X : ℝ → ℝ → ℂ} (p : Physical T lam X)
    (i : 0 < S) (j : S ≤ T) : Physical S lam X := by
  have e : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right j
  exact ⟨i,p.cont.mono (Set.prod_mono e (Set.Subset.refl _)),p.smooth.mono (Set.prod_mono e (Set.Subset.refl _)),
    fun t u => p.slices t (e u),fun t u => p.law t ⟨u.1,u.2.trans_le j⟩⟩

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.physical
#print axioms MigrationGeometry.Carrier.Winding.shorten

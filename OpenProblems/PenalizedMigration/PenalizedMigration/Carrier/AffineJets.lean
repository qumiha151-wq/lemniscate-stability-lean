import PenalizedMigration.Carrier.AffineFamily

/-! # Joint regularity to all orders up to both ends of the slab -/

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

theorem Family.jets (p : Family h m θ A M) (j : ℕ) :
    Jets h j (orbit A) ∧ Jets h j (scalarPath M) := by
  induction j with
  | zero => exact ⟨p.phase,p.coeff⟩
  | succ j ih =>
    refine ⟨⟨p.phase,_,fun z t ht => (p.flow z.1 t ht).1 z.2,phase_jets ih.1 ih.2⟩,
      ⟨p.coeff,_,fun z t ht => (p.flow z.1 t ht).2,?_⟩⟩
    exact ((Jets.const h j (-2)).mul ih.2).mul (mean_jets ih.1 ih.2)

theorem Family.radius (p : Family h m θ A M) (j : ℕ) (r : ℝ) :
    Jets h j (fun z t => scaleR r (A z.1) (M z.1) t) :=
  (Jets.const h j r).mul (mean_jets (p.jets j).1 (p.jets j).2).primitiveT.neg.exp

theorem Family.plane (p : Family h m θ A M) (j : ℕ) (b : ℂ) (r : ℝ) :
    PlaneJets h j (fun z t => Charge.plane b r (A z.1) (M z.1) t z.2) := by
  have q := p.radius j r
  have a := (p.jets j).1
  have v := (motion_jets a (p.jets j).2).relabel (g := fun z : Plane => (z.1,0))
    (contDiff_fst.prodMk contDiff_const)
  exact ((PlaneJets.frozen (contDiff_const (c:=b)) j).add (v.scale q).time).add
    (a.frame.scale q).space

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.jets
#print axioms MigrationGeometry.Carrier.Winding.Family.radius
#print axioms MigrationGeometry.Carrier.Winding.Family.plane

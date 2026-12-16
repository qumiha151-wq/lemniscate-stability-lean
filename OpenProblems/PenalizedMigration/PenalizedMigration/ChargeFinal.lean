import PenalizedMigration.ChargePanel
import PenalizedMigration.ChargeTransfer

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open Parametric GeometricRate Flow ExactInitial.Packed
open AngularPiece.Discount AngularPiece.Discount.Grid.Bounds.ProductTest

variable {x y : Assembly.Boundary}

theorem from_chain (h : Assembly.Chain 0 454 x y) (e : Assembly.Endpoints x y)
    {a : ℝ} (g : Seed.Root a) : Carrier (Seed.curve27 a) 8 := by
  obtain ⟨w⟩ := Assembly.assemble h e g
  let d := w.data
  have er := Grid.errors d.widths d.defect
  have v := d.travel g
  have target := (v.reference d.size (d.position.height v d.size) er).target er
  exact launch target g

/-- All small homotheties of the explicit launch work. The admissible
window is common to every value of the physical penalty. -/
theorem window (h : Assembly.Chain 0 454 x y) (e : Assembly.Endpoints x y) :
    ∃ a : ℝ, Seed.Root a ∧ ∃ ε : ℝ, 0<ε ∧
      ∀ c lam : ℝ, 0<c → |lam*(c*8)^2| < ε → Reaches (Seed.curve27 a) c lam := by
  obtain ⟨a,g⟩ := Seed.root_exists
  obtain ⟨t,θ,ht,p,v,low⟩ := from_chain h e g
  exact ⟨a,g,transfer ht p (by norm_num : (0:ℝ)<8) (Seed.start_periodic a) v
    (fun x => lt_of_lt_of_le (by norm_num) (g.above x)) low⟩

/-- An existence theorem for every positive length penalty. All computational
input sits in exactly the same two premises as in the free-flow theorem. -/
theorem crossing (h : Assembly.Chain 0 454 x y) (e : Assembly.Endpoints x y) :
    ∃ a : ℝ, Seed.Root a ∧ ∀ lam : ℝ, 0 < lam →
      ∃ c : ℝ, 0<c ∧ Reaches (Seed.curve27 a) c lam := by
  obtain ⟨a,g⟩ := Seed.root_exists
  obtain ⟨t,θ,ht,p,v,low⟩ := from_chain h e g
  exact ⟨a,g,fun _ hl => transfer_positive ht p (by norm_num : (0:ℝ)<8)
    (Seed.start_periodic a) v (fun x => lt_of_lt_of_le (by norm_num) (g.above x)) low hl⟩

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.from_chain
#print axioms MigrationGeometry.RestartDuhamel.Charge.window
#print axioms MigrationGeometry.RestartDuhamel.Charge.crossing

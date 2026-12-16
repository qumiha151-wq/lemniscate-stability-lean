import Migration.TimeDataFinal
import Migration.InitialMeanRows
import Migration.ClosureResidualL2

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded ExactInitial.Packed.Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Positive frequencies with a step of two. -/
def ordered : Table → Bool
  | .entry _ _ => true
  | .join n l r => decide (n = 2*l.width) && ordered l && ordered r

theorem range_eq (t : Table) (h : ordered t = true) (k : ℤ) :
    (t.rows k).map Prod.fst = (List.range t.width).map (fun n : ℕ => k+2*(n:ℤ)) := by
  induction t generalizing k with
  | entry r i => simp [Table.rows,Table.width]
  | join n l r a b =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,u⟩,v⟩ := h
    rw [Table.rows,List.map_append,a u,b v,Table.width,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring

def both (t : Table) := t.rows 1 ++ (t.rows 1).map reflectRow

theorem distinct (t : Table) (h : ordered t = true) :
    ((both t).map Prod.fst).Nodup := by
  have a : ((t.rows 1).map Prod.fst).Nodup := by
    rw [range_eq t h]
    have u : Function.Injective (fun n : ℕ => (1:ℤ)+2*(n:ℤ)) := by
      intro x y e
      dsimp only at e
      omega
    exact List.nodup_range.map u
  have b : ∀ x ∈ (t.rows 1).map Prod.fst, 0 < x := by
    rw [range_eq t h]
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    omega
  have e : ((t.rows 1).map reflectRow).map Prod.fst =
      ((t.rows 1).map Prod.fst).map Neg.neg := by rw [List.map_map,List.map_map];rfl
  rw [both,List.map_append,e,List.nodup_append]
  refine ⟨a,a.map neg_injective,?_⟩
  intro x hx y hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  have r := b z hz
  have l := b x hx
  omega

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.range_eq
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Mass.distinct

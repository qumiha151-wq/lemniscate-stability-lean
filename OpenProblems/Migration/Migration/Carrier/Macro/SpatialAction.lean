import Migration.Carrier.Macro.OrderMatrix

/-! # A bounded spatial action from order two to order zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E}

abbrev ContinuousData (a b : ℝ) := DataSum (Paths a b)
abbrev IntegralData (a b : ℝ) := DataSum (Data a b)

def SpatialMap (D : Law a b d) (V : Times S) (L : DataSum E →L[ℂ] DataSum E) :=
  ∀ i j x, get i (L (encoded 2 j x)) = V.op (D.matrix i j) x

variable {D : Law a b d} {L : DataSum E →L[ℂ] DataSum E} {V : Times S}

theorem spatial_exists [CompleteSpace E] (D : Law a b d) (V : Times S) :
    ∃ L, SpatialMap D V L := by
  let T := fun i j => V.op (D.matrix i j)
  have t : EntryBound 0 2 T := by
    apply entry_bound
    intro k
    obtain ⟨M,r,v⟩ := MatrixBound.control D.coefficients k
    refine ⟨M,r,fun i j x => ?_⟩
    have u := v i j
    rw [pow_zero,one_mul] at u ⊢
    exact (V.bound _ x).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))
  obtain ⟨L,p⟩ := t.weighted
  exact ⟨L,fun i j x => (raw_zero i _).symm.trans (p i j x)⟩

theorem SpatialMap.row (z : SpatialMap D V L) (x : DataSum E) (i : Slot) :
    HasSum (fun j => V.op (D.matrix i j) (raw 2 j x)) (get i (L x)) := by
  apply ((get i).hasSum (map_columns L x)).congr_fun
  intro j
  rw [← z i, encoded_raw]

theorem SpatialMap.equal {M : DataSum E →L[ℂ] DataSum E} (z : SpatialMap D V L)
    (r : SpatialMap D V M) : L=M := by
  apply ContinuousLinearMap.ext
  intro x
  exact data_ext fun i => (z.row x i).unique (r.row x i)

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.spatial_exists
#print axioms MigrationGeometry.Carrier.Macro.SpatialMap.row

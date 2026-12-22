import Migration.Carrier.Macro.IntegralTrial

/-! # Two iterations turn integrable forcing into continuous forcing -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {a b d : ℝ} {D : Law a b d}
  {L K P : ContinuousData a b →L[ℂ] ContinuousData a b}
  {l : a ≤ b}

variable {A B M H : IntegralData a b →L[ℂ] IntegralData a b}
  {U Y : IntegralData a b →L[ℂ] ContinuousData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}
  {Z : ContinuousData a b →L[ℂ] ContinuousData a b}

variable {T : Slot → Slot → Data a b →L[ℂ] Paths a b}

theorem stored_defect (m : Assembles M (scaled (massScale a b) T))
    (h : Weighted 1 0 H (scaled (massScale a b) T)) (x : IntegralData a b)
    (i : Slot) : raw 1 i (H x) = get i (M x) := by
  apply (h.row x i).unique
  exact (m.row x i).congr_fun fun j => by rw [raw_zero]

theorem twice_row (m : Assembles M (scaled (massScale a b) T))
    (h : Weighted 1 0 H (scaled (massScale a b) T))
    (y : Weighted 0 1 Y T) (x : IntegralData a b) (i : Slot) :
    HasSum (fun j => T i j (get j (M x))) (get i (Y (H x))) := by
  rw [← raw_zero]
  exact (y.row _ i).congr_fun fun j => by rw [stored_defect m h]

theorem twice_integral (m : Assembles M (scaled (massScale a b) T))
    (h : Weighted 1 0 H (scaled (massScale a b) T)) (y : Weighted 0 1 Y T)
    (j : Lifts 0 (incl a b) J) (x : IntegralData a b) :
    J (Y (H x)) = M (M x) := by
  apply data_ext
  intro i
  rw [j.plain]
  exact ((incl a b).hasSum (twice_row m h y x i)).unique (m.row _ _)

theorem defect_incl (k : Assembles K (scaled (supScale a b) T))
    (m : Assembles M (scaled (massScale a b) T)) (j : Lifts 0 (incl a b) J)
    (x : ContinuousData a b) : M (J x) = J (K x) := by
  apply data_ext
  intro i
  rw [j.plain]
  apply (m.row _ _).unique
  exact ((incl a b).hasSum (k.row x i)).congr_fun fun r => by rw [j.plain]; rfl

theorem twice_continuous (k : Assembles K (scaled (supScale a b) T))
    (m : Assembles M (scaled (massScale a b) T))
    (h : Weighted 1 0 H (scaled (massScale a b) T)) (y : Weighted 0 1 Y T)
    (j : Lifts 0 (incl a b) J) (x : ContinuousData a b) :
    Y (H (J x)) = K (K x) := by
  apply data_ext
  intro i
  apply (twice_row m h y _ i).unique
  exact (k.row (K x) i).congr_fun fun r => by rw [defect_incl k m j,j.plain]; rfl

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.twice_integral
#print axioms MigrationGeometry.Carrier.Macro.twice_continuous

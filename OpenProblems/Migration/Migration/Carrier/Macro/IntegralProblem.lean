import Migration.Carrier.Macro.EntryLift

/-! # The integral problem keeps the continuous trace as a separate variable -/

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

structure SolvesI (A : IntegralData a b →L[ℂ] IntegralData a b)
    (u : ContinuousData a b) (v f : IntegralData a b) : Prop where
  trace : ∀ i, raw 2 i v = incl a b (get i u)
  evolves : ∀ i, Evolves (get i u) (get i (f+A v))

theorem SolvesI.add {u w : ContinuousData a b} {v f z g : IntegralData a b}
    (p : SolvesI A u v f) (r : SolvesI A w z g) :
    SolvesI A (u+w) (v+z) (f+g) where
  trace i := by rw [map_add,map_add (get i),map_add (incl a b),p.trace,r.trace]
  evolves i := by
    rw [map_add A,add_add_add_comm,map_add (get i),map_add (get i)]
    exact evolves_add (p.evolves i) (r.evolves i)

theorem integral_cols
    (s : ∀ j x, SolvesI A (U (put j x)) (B (put j x)) (put j x - M (put j x)))
    (x : IntegralData a b) : SolvesI A (U x) (B x) (x - M x) where
  trace i := by
    apply ((raw 2 i).hasSum (map_columns B x)).unique
    exact ((incl a b).hasSum ((get i).hasSum (map_columns U x))).congr_fun
      fun j => (s j (get j x)).trace i
  evolves i := evolves_sum (fun j => (s j (get j x)).evolves i)
    ((get i).hasSum (map_columns U x)) ((get i).hasSum
      (((data_cols x).sub (map_columns M x)).add (A.hasSum (map_columns B x))))

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.SolvesI.add
#print axioms MigrationGeometry.Carrier.Macro.integral_cols

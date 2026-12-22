import Migration.Carrier.Macro.SpatialAction

/-! # The normalized graph for continuous time data is linear and closed under series -/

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

theorem evolves_add {x y : Paths a b} {f g : Data a b} (u : Evolves x f) (v : Evolves y g) :
    Evolves (x+y) (f+g) := by
  intro t s
  rw [ContinuousMap.add_apply,ContinuousMap.add_apply,map_add,map_add]
  rw [add_sub_add_comm,add_sub_add_comm (cumulative t f),u t s,v t s]

/-- The candidate u stores the two frequency weights. The right side is unweighted. -/
def SolvesC (L : ContinuousData a b →L[ℂ] ContinuousData a b) (u f : ContinuousData a b) :=
  ∀ i, Evolves (raw 2 i u) (incl a b (get i (f + L u)))

theorem continuous_linear (L : ContinuousData a b →L[ℂ] ContinuousData a b) :
    LinearPairs (SolvesC L) where
  zero := by
    intro i t s
    simp
  add := by
    intro u v x y r h i
    rw [map_add L,add_add_add_comm,map_add (raw 2 i),map_add (get i),map_add (incl a b)]
    exact evolves_add (r i) (h i)
  smul := by
    intro z u x r i
    rw [map_smul,map_smul,← smul_add,map_smul,map_smul]
    exact (r i).smul z

theorem continuous_cols (h : ∀ j x, SolvesC L (P (put j x)) (put j x - K (put j x)))
    (y : ContinuousData a b) : SolvesC L (P y) (y - K y) := by
  intro i
  have s := data_cols y
  exact evolves_sum (fun j => h j (get j y) i) ((raw 2 i).hasSum (P.hasSum s))
    ((incl a b).hasSum ((get i).hasSum ((s.sub (K.hasSum s)).add (L.hasSum (P.hasSum s)))))

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.continuous_linear
#print axioms MigrationGeometry.Carrier.Macro.continuous_cols

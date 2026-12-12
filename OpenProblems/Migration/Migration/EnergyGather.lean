import Migration.EnergyColumnArithmetic

/-! From disjoint, individually checked time rows to the full array. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
set_option maxHeartbeats 1000000

def AtTime (f : Mode) (k : ℕ) (l : List Raw) (z : Code) : Prop :=
  ∀j : ℤ, pack (series f l) j 5400 320 = if j.natAbs=k then complex z else 0

inductive Columns (f : Mode) (g : ℕ→Code) : ℕ → List (List Raw) → Prop
  | nil (s : ℕ) : Columns f g s []
  | cons {s : ℕ} {l : List Raw} {ls : List (List Raw)}
      (head : AtTime f s l (g s)) (tail : Columns f g (s+1) ls) :
      Columns f g s (l::ls)

theorem Columns.join {f : Mode} {g : ℕ→Code} {s : ℕ} {ls : List (List Raw)}
    (h : Columns f g s ls) (j : ℤ) :
    pack (series f ls.flatten) j 5400 320 =
      if s ≤ j.natAbs ∧ j.natAbs<s+ls.length then complex (g j.natAbs) else 0 := by
  induction h with
  | nil s =>
    rw [List.length_nil,if_neg (by omega)]
    simp [series,row,pack]
  | @cons s l ls head _ ih =>
    have ap : series f (l++ls.flatten)=series f l+series f ls.flatten := row_append .. 
    rw [List.flatten_cons,ap,pack_add,head j,ih,List.length_cons]
    by_cases e : j.natAbs=s
    · rw [if_pos e,if_neg (by omega),if_pos (by omega),e,add_zero]
    rw [if_neg e,zero_add]
    split <;> split <;> first | rfl | omega

def clippedCodes (g : ℕ → Code) (j : ℤ) : Code :=
  if j.natAbs<11 then g j.natAbs else (0,0)

theorem Columns.gather {f : Mode} {g : ℕ→Code} {ls : List (List Raw)}
    (h : Columns f g 0 ls) (length : ls.length=11) :
    Gather (series f ls.flatten) (clippedCodes g) := by
  intro j
  rw [h.join,length]
  by_cases e : j.natAbs<11 <;> simp [clippedCodes,e,complex,gauss]

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.Columns.gather

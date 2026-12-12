import Migration.EnergyColumns

/-! Piecewise kernel reduction with independently specified intermediate
words. A split is accepted only if both exact identities hold. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput

def trim (k : ℕ) (z : ℤ) :=
  if k=0 then z else (z + ((1:ℤ) <<< (320*k-1))) >>> (320*k)

def middleBits (n : ℕ) (z : ℤ) : ℤ :=
  let skip := 5400-n
  let len := 2*n+1
  let quotient := trim skip z
  (quotient - ((trim len quotient) <<< (320*len))) <<< (320*skip)

def takeMiddle (n : ℕ) (z : Code) : Code :=
  (middleBits n z.1,middleBits n z.2)

def remove (z u : Code) : Code := (z.1-u.1,z.2-u.2)

theorem splitTest {j : ℕ} {f : Mode} {ll : List (List Raw)} {z : Code} (k : ℕ) (u : Code)
    (a : testColumn j f (ll.take k) u)
    (b : testColumn j f (ll.drop k) (remove z u)) : testColumn j f ll z := by
  rw [←List.take_append_drop k ll]
  obtain ⟨x,y⟩ := a
  obtain ⟨w,v⟩ := b
  constructor
  · simpa only [inBounds,List.all_append,Bool.and_eq_true_iff] using And.intro x w
  · rw [combine_eq,List.flatten_append,written_append,←combine_eq,←combine_eq,y,v]
    simp [plus,remove]

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.splitTest

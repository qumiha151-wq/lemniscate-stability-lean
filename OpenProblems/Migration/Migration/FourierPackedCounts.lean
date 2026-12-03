import Migration.FourierPackedData
import Migration.FourierRawArithmetic

namespace MigrationGeometry.NormalJacobi.Rounding.Input

def addCounts (u v : Nat × Nat) : Nat × Nat := (u.1+v.1,u.2+v.2)

theorem pureCounts_cons (s : Spec) (a : Raw) (t : List Raw) :
    pureCounts s (a::t)=addCounts (a.countPair s) (pureCounts s t) := by rfl

theorem pureCounts_append (s : Spec) (a b : List Raw) :
    pureCounts s (a++b)=addCounts (pureCounts s a) (pureCounts s b) := by
  induction a with
  | nil => simp [pureCounts,addCounts]
  | cons x xs ih =>
    simp only [List.cons_append,pureCounts_cons,ih,addCounts,Nat.add_assoc]

def packedCounts (s : Spec) (w : WordWidths) (chunks : List (Nat × Nat)) : Nat × Nat :=
  chunks.foldr (fun z v=>addCounts (pureCounts s (w.unpack z.1 z.2)) v) (0,0)

theorem packedCounts_cons (s : Spec) (w : WordWidths) (z : Nat × Nat) (a : List (Nat × Nat)) :
    packedCounts s w (z::a)=addCounts (pureCounts s (w.unpack z.1 z.2)) (packedCounts s w a) := rfl

theorem packedCounts_append (s : Spec) (w : WordWidths) (a b : List (Nat × Nat)) :
    packedCounts s w (a++b)=addCounts (packedCounts s w a) (packedCounts s w b) := by
  induction a with
  | nil => simp [packedCounts,addCounts]
  | cons x xs ih => simp only [List.cons_append,packedCounts_cons,ih,addCounts,Nat.add_assoc]

theorem pureCounts_unpackBlocks (s : Spec) (w : WordWidths) (chunks : List (Nat × Nat)) :
    pureCounts s (unpackBlocks w chunks)=packedCounts s w chunks := by
  induction chunks with
  | nil => rfl
  | cons x xs ih =>
    change pureCounts s (w.unpack x.1 x.2 ++ unpackBlocks w xs) =
      addCounts (pureCounts s (w.unpack x.1 x.2)) (packedCounts s w xs)
    rw [pureCounts_append,ih]

theorem pureFits_of_packedCounts (s : Spec) (w : WordWidths) (chunks : List (Nat × Nat))
    (L cap radius C E : Nat) (h : packedCounts s w chunks=(C,E))
    (q : decide (0<s.divisor ∧ 0<s.grid ∧ 0<L ∧ C*L=cap*s.grid ∧ E*L=radius*(s.divisor*s.grid))=true) :
    pureFits s (unpackBlocks w chunks) L cap radius=true := by
  unfold pureFits
  rw [pureCounts_unpackBlocks,h]
  exact q

end MigrationGeometry.NormalJacobi.Rounding.Input

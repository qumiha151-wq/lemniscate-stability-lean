import Migration.InitialMeanFourier

namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Table

def width : Table→ℕ
  | entry _ _=>1
  | join _ l r=>l.width+r.width

def canonical : Table→Bool
  | entry _ _=>true
  | join s l r=>decide (s=l.width) && l.canonical && r.canonical

theorem indices_range (t:Table) (ht:t.canonical=true) (k:ℤ) :
    (t.rows k).map Prod.fst=(List.range t.width).map (fun n:ℕ=>k+(n:ℤ)) := by
  induction t generalizing k with
  | entry r i=>simp [rows,width]
  | join n l r hl hr=>
    simp only [canonical,Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨rfl,cl⟩,cr⟩:=ht
    rw [rows,List.map_append,hl cl,hr cr,width,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,Nat.cast_add]
    ring

theorem nodup_indices (t:Table) (ht:t.canonical=true) (k:ℤ) :
    ((t.rows k).map Prod.fst).Nodup := by
  rw [indices_range t ht k]
  apply List.Nodup.map _
  · exact List.nodup_range
  · intro x y eq
    simpa using eq

theorem energy_rows (k:ℤ) (t:Table) :
    ((t.rows k).map (fun m=>m.2.1^2+m.2.2^2)).sum=(t.energy:ℤ) := by
  induction t generalizing k with
  | entry a b =>
    simp only [rows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,energy,
      Nat.cast_add,Nat.cast_pow,Int.natCast_natAbs,sq_abs]
  | join n l r hl hr =>
    simp only [rows,List.map_append,List.sum_append,hl,hr,energy,Nat.cast_add]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Table

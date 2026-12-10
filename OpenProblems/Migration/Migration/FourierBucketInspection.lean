import Migration.FourierBucketBlocks

namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw

/-- Inspect each stored coefficient once for its time, spatial box and real zero mode. -/
def inspected (j T K : ℕ) (xs : List Raw) : Bool :=
  xs.all fun a=>decide (a.time=j ∧ a.time≤T ∧ a.space≤K ∧ (a.space≠0 ∨ a.im=0))

theorem inspected_append (j T K : ℕ) (xs ys : List Raw) :
    inspected j T K (xs++ys)=(inspected j T K xs && inspected j T K ys) :=
  List.all_append

def inspectedBuckets (T K : ℕ) : ℕ → List (List Raw) → Bool
  | _,[] => true
  | j,x::xs => inspected j T K x && inspectedBuckets T K (j+1) xs

theorem inspected_buckets_sound (j T K : ℕ) (xs : List (List Raw))
    (ok : inspectedBuckets T K j xs=true) :
    indexedTimes j xs=true ∧ xs.flatten.all (fun a=>decide (a.time≤T ∧ a.space≤K))=true ∧
    zeroInput xs.flatten=true := by
  induction xs generalizing j with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨ht,hb,hz⟩:=ih _ tail
    have spec (a : Raw) (ha : a∈x) : a.time=j ∧ a.time≤T ∧ a.space≤K ∧ (a.space≠0 ∨ a.im=0) :=
      of_decide_eq_true (List.all_eq_true.mp head a ha)
    refine ⟨Bool.and_eq_true_iff.mpr ⟨?_,ht⟩,?_,?_⟩
    · exact List.all_eq_true.mpr fun a ha=>beq_iff_eq.mpr (spec a ha).1
    · rw [List.flatten_cons,List.all_append,Bool.and_eq_true]
      exact ⟨List.all_eq_true.mpr fun a ha=>decide_eq_true ⟨(spec a ha).2.1,(spec a ha).2.2.1⟩,hb⟩
    · change (x++xs.flatten).all (fun a=>decide (a.space≠0 ∨ a.im=0))=true
      rw [List.all_append,Bool.and_eq_true]
      exact ⟨List.all_eq_true.mpr fun a ha=>decide_eq_true (spec a ha).2.2.2,hz⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.inspected_buckets_sound

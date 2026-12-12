import Migration.MomentSquareWords

/-! Per-row certificate for the support intervals and integer mass. -/

namespace MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments

def legal (j lo hi : ℕ) (a : Raw) : Bool :=
  decide (a.time=j ∧ lo≤a.space ∧ a.space≤hi)

def inspect (j lo hi fee : ℕ) (xs : List (List Raw)) : Bool :=
  xs.all (fun p => p.all (legal j lo hi)) && ((xs.map squareCost).sum == fee)

structure Checked (lo hi fee : ℕ) (l : List Raw) : Prop where
  range : ∀ a∈l, a.time≤10 ∧ lo≤a.space ∧ a.space≤hi
  cost : squareCost l=fee

theorem checked_join {lo hi c d : ℕ} {l r : List Raw}
    (h : Checked lo hi c l) (f : Checked lo hi d r) : Checked lo hi (c+d) (l++r) := by
  constructor
  · intro a ha
    exact (List.mem_append.mp ha).elim (h.range a) (f.range a)
  · rw [←h.cost,←f.cost]
    simp [squareCost]

theorem checked_nil (lo hi : ℕ) : Checked lo hi 0 [] := ⟨by simp,rfl⟩

theorem inspection {j lo hi fee : ℕ} {xs : List (List Raw)} (hj : j≤10)
    (h : inspect j lo hi fee xs = true) : Checked lo hi fee xs.flatten := by
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro a ha
    obtain ⟨p,hp,ha⟩ := List.mem_flatten.mp ha
    have t : a.time=j ∧ lo≤a.space ∧ a.space≤hi := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp b p hp) a ha)
    exact ⟨t.1.trans_le hj,t.2⟩
  · rw [←beq_iff_eq.mp c]
    clear h b c
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      simpa [squareCost] using congrArg (fun z => squareCost p+z) ih

end MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords.inspection

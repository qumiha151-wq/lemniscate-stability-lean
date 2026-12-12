import LengthGrowth.ActualFlow.RotatingColumns

noncomputable section
namespace LengthGrowth.RotatingFront.Matching.Chain

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
  (M : Fin n → E →L[ℝ] E) (B : E →L[ℝ] G) (H : G →L[ℝ] E)

/-- The ordered product from time j to i, extended by zero for i < j. -/
def transfer : ℕ → ℕ → E →L[ℝ] E
  | 0, j => if j = 0 then .id ℝ E else 0
  | i+1, j => if j = i+1 then .id ℝ E
    else (if h : i < n then M ⟨i,h⟩ else 0).comp (transfer i j)

theorem transfer_self (i : ℕ) : transfer M i i = .id ℝ E := by
  cases i <;> simp [transfer]

theorem transfer_zero (i j : ℕ) (h : i < j) : transfer M i j = 0 := by
  induction i with
  | zero => simp [transfer, Nat.ne_of_gt h]
  | succ i ih =>
    rw [transfer, if_neg (Nat.ne_of_gt h), ih (by omega)]
    ext
    simp

theorem transfer_step (i : Fin n) (j : ℕ) (v : E) :
    transfer M (i.val+1) j v =
      M i (transfer M i.val j v) + if j = i.val+1 then v else 0 := by
  by_cases h : j = i.val+1
  · rw [h, transfer_self, transfer_zero M i.val (i.val+1) (by omega)]
    simp
  · rw [transfer, if_neg h, dif_pos i.isLt, if_neg h]
    simp

theorem via {i k j : ℕ} (h : k ≤ i) (h' : j ≤ k) (v : E) :
    transfer M i k (transfer M k j v) = transfer M i j v := by
  induction i, h using Nat.le_induction with
  | base => rw [transfer_self]; rfl
  | succ i _ ih =>
    rw [transfer, transfer, if_neg (by omega),
      if_neg (by omega), ContinuousLinearMap.comp_apply, ih]
    rfl

def Z (i : ℕ) : G →L[ℝ] E := (transfer M i 0).comp H

def Q (j : ℕ) : E →L[ℝ] G := B.comp (transfer M n j)

/-- The second index is the node where the impulse has arrived. -/
def D (i j : ℕ) : E →L[ℝ] E := transfer M i j - (Z M H i).comp (Q M B j)

theorem Z_apply (i : ℕ) (w : G) : Z M H i w = transfer M i 0 (H w) := rfl

theorem Q_apply (j : ℕ) (v : E) : Q M B j v = B (transfer M n j v) := rfl

theorem D_apply (i j : ℕ) (v : E) :
    D M B H i j v = transfer M i j v - Z M H i (Q M B j v) := rfl

theorem Z_via {i k : ℕ} (h : k ≤ i) (w : G) :
    transfer M i k (Z M H k w) = Z M H i w :=
  via M h (Nat.zero_le k) (H w)

theorem Q_via {k j : ℕ} (h : k ≤ n) (h' : j ≤ k) (v : E) :
    Q M B k (transfer M k j v) = Q M B j v :=
  congrArg B (via M h h' v)

variable (hit : ∀ w, B (Z M H n w) = w)
include hit in
theorem Q_Z {k : ℕ} (h : k ≤ n) (w : G) : Q M B k (Z M H k w) = w := by
  rw [Q_apply, Z_via M H h, hit]

include hit in
theorem D_via {i k j : ℕ} (h : k ≤ i) (h' : j ≤ k) (hn : k ≤ n) :
    D M B H i j = (D M B H i k).comp (D M B H k j) := by
  ext v
  rw [ContinuousLinearMap.comp_apply, D_apply, D_apply, D_apply,
    map_sub, map_sub,
    Q_via M B hn h', Q_Z M B H hit hn, sub_self, map_zero, sub_zero,
    via M h h', Z_via M H h]

/-- Moving both ends to coarse nodes. The additional local term appears
only when the left and right anchors are in the opposite order. -/
theorem anchored {i l r j : ℕ} (hl : l ≤ i) (hr : j ≤ r) (hn : r ≤ n) :
    D M B H i j =
      ((transfer M i l).comp (D M B H l r)).comp (transfer M r j) +
        if l < r then transfer M i j else 0 := by
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    D_apply, Q_via M B hn hr, map_sub, Z_via M H hl]
  by_cases h : l < r
  · rw [if_pos h, transfer_zero M l r h]
    simp
    abel
  · have le := Nat.le_of_not_lt h
    rw [if_neg h, via M le hr, via M hl (hr.trans le)]
    simp

/-- The sole inverse condition is on the initial-to-terminal map. -/
def columns (L : Submodule ℝ E) (init : ∀ w, H w ∈ L)
    (hit : ∀ w, B (Z M H n w) = w)
    (z : ∀ i ≤ n, ‖Z M H i‖ ≤ 30)
    (d : ∀ i ≤ n, ∀ j ≤ n, ‖D M B H i j‖ ≤ 10000) : Columns M L B where
  Z i := Z M H i.val
  D i j := D M B H i.val (j.val+1)
  initZ w := by simpa [Z,transfer] using init w
  initD j v := by
    change D M B H 0 (j.val+1) v ∈ L
    rw [D_apply, transfer_zero M 0 _ (by omega)]
    simpa [Z,transfer] using L.neg_mem (init (Q M B (j.val+1) v))
  nextZ i w := by
    change Z M H (i.val+1) w = M i (Z M H i.val w)
    simp only [Z_apply, transfer_step, Ne.symm (Nat.succ_ne_zero i.val),
      if_false, add_zero]
  nextD i j v := by
    change D M B H (i.val+1) (j.val+1) v =
      M i (D M B H i.val (j.val+1) v) + if j = i then v else 0
    rw [D_apply, D_apply, transfer_step, Z_apply, transfer_step, Z_apply, map_sub]
    simp only [Nat.succ.injEq, Fin.val_inj, Ne.symm (Nat.succ_ne_zero i.val),
      if_false, add_zero]
    abel
  endZ := hit
  endD j v := by
    change B (D M B H n (j.val+1) v) = 0
    rw [D_apply, map_sub, hit, Q_apply, sub_self]
  zBound i := z i.val (by omega)
  dBound i j := d i.val (by omega) (j.val+1) (by omega)

end LengthGrowth.RotatingFront.Matching.Chain
#print axioms LengthGrowth.RotatingFront.Matching.Chain.columns
#print axioms LengthGrowth.RotatingFront.Matching.Chain.D_via
#print axioms LengthGrowth.RotatingFront.Matching.Chain.anchored

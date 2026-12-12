import LengthGrowth.ActualFlow.RotatingChain

noncomputable section
namespace LengthGrowth.RotatingFront.Matching.Chain

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (M : Fin 896 → E →L[ℝ] E) (B : E →L[ℝ] G) (H : G →L[ℝ] E)

/-- Green bounds on fourteen cells. The scalar sequence u bounds all
earlier terminal columns. The direct forward check is only on neighbours. -/
structure Compact (u : ℕ → ℝ) : Prop where
  hit : ∀ w, B (Z M H 896 w) = w
  term : ∀ i ≤ 14, ‖Z M H (64*i)‖ ≤ 1
  major : ∀ i < 14, ‖Z M H (64*i)‖ ≤ u (i+1)
  inc : ∀ i < 14, u i ≤ u (i+1)
  back : ∀ j ≤ 14, u j * ‖Q M B (64*j)‖ ≤ 2
  diag : ∀ i ≤ 14, ‖D M B H (64*i) (64*i)‖ ≤ 4
  near : ∀ i < 14, ‖D M B H (64*(i+1)) (64*i)‖ ≤
    if i = 0 then 141/100 else 6/5
  left : ∀ i ≤ 896, ‖transfer M i (64*(i/64))‖ ≤ 21
  right : ∀ j ≤ 896, ‖transfer M (64*((j+63)/64)) j‖ ≤ 28
  short : ∀ b < 14, ∀ i ≤ 64*(b+1), ∀ j, 64*b ≤ j → j ≤ i →
    ‖transfer M i j‖ ≤ 8700

namespace Compact

variable {M B H} {u : ℕ → ℝ} (c : Compact M B H u)

include c in
theorem backward {i j : ℕ} (h : i < j) (hj : j ≤ 14) :
    ‖D M B H (64*i) (64*j)‖ ≤ 2 := by
  have z : ‖Z M H (64*i)‖ ≤ u j := by
    have le : i+1 ≤ j := h
    induction j, le using Nat.le_induction with
    | base => exact c.major i (by omega)
    | succ j _ ih => exact (ih (by omega) (by omega)).trans (c.inc j (by omega))
  unfold D
  rw [transfer_zero M _ _ (by omega), zero_sub, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right z (norm_nonneg _)).trans (c.back j hj))

include c in
theorem forward_aux {j k : ℕ} (h : j+1+k ≤ 14) :
    ‖D M B H (64*(j+1+k)) (64*j)‖ ≤ 141/100 * (6/5)^k := by
  induction k with
  | zero =>
    rw [Nat.add_zero, pow_zero, mul_one]
    apply (c.near j (by omega)).trans
    split <;> norm_num
  | succ k ih =>
    have hk : j+1+k < 14 := by omega
    have a := c.near (j+1+k) hk
    rw [if_neg (by omega)] at a
    rw [D_via M B H c.hit (k := 64*(j+1+k)) (by omega) (by omega) (by omega)]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply (mul_le_mul a (ih hk.le) (norm_nonneg _) (by norm_num)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

include c in
theorem forward {i j : ℕ} (h : j ≤ i) (hi : i ≤ 14) :
    ‖D M B H (64*i) (64*j)‖ ≤ 16 := by
  rcases h.eq_or_lt with rfl | lt
  · exact (c.diag _ hi).trans (by norm_num)
  · have eq : i = j+1+(i-(j+1)) := by omega
    have a := c.forward_aux (j := j) (k := i-(j+1)) (by omega)
    rw [← eq] at a
    apply a.trans
    have p : (6/5:ℝ)^(i-(j+1)) ≤ (6/5:ℝ)^13 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 141/100)).trans (by norm_num)

include c in
theorem terminal {i : ℕ} (hi : i ≤ 896) : ‖Z M H i‖ ≤ 30 := by
  have e : Z M H i = (transfer M i (64*(i/64))).comp (Z M H (64*(i/64))) := by
    ext w
    exact (Z_via M H (by omega : 64*(i/64) ≤ i) w).symm
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (c.left i hi) (c.term (i/64) (by omega)) (norm_nonneg _)
      (by norm_num)).trans (by norm_num))

include c in
theorem all {i j : ℕ} (hi : i ≤ 896) (hj : j ≤ 896) :
    ‖D M B H i j‖ ≤ 10000 := by
  let l := i/64
  let r := (j+63)/64
  have a : 64*l ≤ i := by omega
  have b : j ≤ 64*r := by omega
  have d : 64*r ≤ 896 := by omega
  have cmp (x : ℝ) (hx : ‖D M B H (64*l) (64*r)‖ ≤ x) :
      ‖((transfer M i (64*l)).comp (D M B H (64*l) (64*r))).comp
        (transfer M (64*r) j)‖ ≤ 21*x*28 := by
    have v := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (c.left i hi) hx (norm_nonneg _) (by norm_num))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul v (c.right j hj) (norm_nonneg _) ((norm_nonneg _).trans v))
  rw [anchored M B H a b d]
  by_cases h : 64*l < 64*r
  · rw [if_pos h]
    have s : ‖transfer M i j‖ ≤ 8700 := by
      by_cases hji : j ≤ i
      · exact c.short l (by omega) i (by omega) j (by omega) hji
      · rw [transfer_zero M i j (by omega), norm_zero]
        norm_num
    exact (norm_add_le _ _).trans ((add_le_add
      (cmp 2 (c.backward (by omega) (by omega))) s).trans (by norm_num))
  · rw [if_neg h, add_zero]
    exact (cmp 16 (c.forward (by omega) (by omega))).trans (by norm_num)

/-- The original matching theorem can use these columns directly. -/
def toColumns (c : Compact M B H u) (L : Submodule ℝ E) (init : ∀ w, H w ∈ L) :
    Columns M L B :=
  columns M B H L init c.hit (fun _ hi => c.terminal hi) (fun _ hi _ hj => c.all hi hj)

end Compact
end LengthGrowth.RotatingFront.Matching.Chain
#print axioms LengthGrowth.RotatingFront.Matching.Chain.Compact.toColumns

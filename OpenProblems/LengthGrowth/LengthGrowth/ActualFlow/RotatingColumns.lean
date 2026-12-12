import LengthGrowth.ActualFlow.RotatingSlab

noncomputable section
open Set Metric Filter Topology
namespace LengthGrowth.RotatingFront.Matching
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

/-- One column block for terminal data, and one for forcing in each
transition. The column hypotheses are pointwise linear identities. -/
structure Columns (M : Fin n → E →L[ℝ] E) (L : Submodule ℝ E) (B : E →L[ℝ] G) where
  Z : Fin (n+1) → G →L[ℝ] E
  D : Fin (n+1) → Fin n → E →L[ℝ] E
  initZ : ∀ w, Z 0 w ∈ L
  initD : ∀ j v, D 0 j v ∈ L
  nextZ : ∀ i w, Z i.succ w = M i (Z i.castSucc w)
  nextD : ∀ i j v, D i.succ j v = M i (D i.castSucc j v) + if j=i then v else 0
  endZ : ∀ w, B (Z (Fin.last n) w) = w
  endD : ∀ j v, B (D (Fin.last n) j v) = 0
  zBound : ∀ i, ‖Z i‖ ≤ 30
  dBound : ∀ i j, ‖D i j‖ ≤ 10000

namespace Columns
variable {M : Fin n → E →L[ℝ] E} {L : Submodule ℝ E} {B : E →L[ℝ] G}
  (c : Columns M L B)

def solve (v : Fin n → E) (w : G) (i : Fin (n+1)) : E :=
  c.Z i w + ∑ j, c.D i j (v j)

theorem start (v : Fin n → E) (w : G) : c.solve v w 0 ∈ L :=
  L.add_mem (c.initZ w) (L.sum_mem fun j _ => c.initD j _)

theorem terminal (v : Fin n → E) (w : G) : B (c.solve v w (Fin.last n)) = w := by
  simp [solve,map_sum,c.endZ,c.endD]

theorem transition (v : Fin n → E) (w : G) (i : Fin n) :
    c.solve v w i.succ = M i (c.solve v w i.castSucc)+v i := by
  simp only [solve,c.nextZ,c.nextD,map_add,map_sum,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' _ i,if_pos (Finset.mem_univ _),add_assoc]

theorem difference (v v' : Fin n → E) (w w' : G) :
    c.solve v w - c.solve v' w' = c.solve (v-v') (w-w') := by
  funext i
  simp only [Pi.sub_apply,solve,map_sub,Finset.sum_sub_distrib]
  abel

theorem bound (hn : n ≤ 896) (v : Fin n → E) (w : G) :
    ‖c.solve v w‖ ≤ 30*‖w‖ + 8960000*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (norm_add_le _ _).trans
  refine add_le_add (((c.Z i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (c.zBound i) (norm_nonneg _))) ?_
  calc
    _ ≤ ∑ j, ‖c.D i j (v j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, 10000*‖v‖ := Finset.sum_le_sum fun j _ =>
      ((c.D i j).le_opNorm _).trans (mul_le_mul (c.dBound i j)
        (norm_le_pi_norm v j) (norm_nonneg _) (by norm_num))
    _ = (n:ℝ)*(10000*‖v‖) := by simp
    _ ≤ _ := by
      have h : (n:ℝ) ≤ 896 := by exact_mod_cast hn
      linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg v)]

/-- Exact matching on the finite interval, using a small terminal graph.
The raw column norms, without any assumed nonlinear solver, suffice. -/
theorem match_nodes [CompleteSpace E] (K : Columns M L B)
    (hn : n ≤ 896) (r : Fin n → E → E) (tail : E → G)
    (size : ∀ i x, ‖x‖ ≤ radius → ‖r i x‖ ≤ 5/10^22)
    (lip : ∀ i x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      ‖r i x - r i y‖ ≤ 3/10^9*‖x-y‖)
    (ts : ∀ x, ‖x‖ ≤ radius → ‖tail x‖ ≤ 1/10^15)
    (tl : ∀ x y, ‖x‖ ≤ radius → ‖y‖ ≤ radius →
      ‖tail x-tail y‖ ≤ 1/50*‖x-y‖) :
    ∃ u : Fin (n+1) → E, ‖u‖ ≤ radius ∧ u 0 ∈ L ∧
      (∀ i : Fin n, u i.succ = M i (u i.castSucc)+r i (u i.castSucc)) ∧
      B (u (Fin.last n)) = tail (u (Fin.last n)) := by
  let R (u : Fin (n+1) → E) (i : Fin n) := r i (u i.castSucc)
  let T (u : Fin (n+1) → E) := tail (u (Fin.last n))
  let F (u : Fin (n+1) → E) := K.solve (R u) (T u)
  have maps (u : Fin (n+1) → E) (hu : ‖u‖ ≤ radius) : ‖F u‖ ≤ radius := by
    have ht : ‖T u‖ ≤ 1/10^15 := ts _ ((norm_le_pi_norm u _).trans hu)
    have hr : ‖R u‖ ≤ 5/10^22 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
        size i _ ((norm_le_pi_norm u _).trans hu)
    apply (K.bound hn _ _).trans
    unfold radius
    linarith only [ht,hr]
  have contraction (u v : Fin (n+1) → E) (hu : ‖u‖ ≤ radius) (hv : ‖v‖ ≤ radius) :
      ‖F u - F v‖ ≤ 3/4*‖u-v‖ := by
    have ht : ‖T u - T v‖ ≤ 1/50*‖u-v‖ :=
      (tl _ _ ((norm_le_pi_norm u _).trans hu) ((norm_le_pi_norm v _).trans hv)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-v) (Fin.last n)) (by norm_num))
    have hr : ‖R u - R v‖ ≤ 3/10^9*‖u-v‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        (lip i _ _ ((norm_le_pi_norm u _).trans hu) ((norm_le_pi_norm v _).trans hv)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u-v) i.castSucc) (by norm_num))
    unfold F
    rw [K.difference]
    apply (K.bound hn _ _).trans
    linarith only [ht,hr,norm_nonneg (u-v)]
  obtain ⟨u,hu,h⟩ := ball_fixed radius_pos.le F maps contraction
  have H := K.start (R u) (T u)
  have J := K.terminal (R u) (T u)
  have e : K.solve (R u) (T u) = u := h
  rw [e] at H J
  refine ⟨u,hu,H,fun i => ?_,J⟩
  have m := K.transition (R u) (T u) i
  rw [e] at m
  exact m

end Columns
end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.Columns.match_nodes

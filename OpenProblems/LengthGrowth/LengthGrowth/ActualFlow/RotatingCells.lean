import LengthGrowth.ActualFlow.RotatingCompact

noncomputable section
namespace LengthGrowth.RotatingFront.Matching.Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (M : Fin n → E →L[ℝ] E)

/-- A scalar summary for all consecutive products in one cell. -/
structure Cell (l r : ℕ) (f g u : ℝ) : Prop where
  order : l ≤ r
  front : ∀ i, l ≤ i → i ≤ r → ‖transfer M i l‖ ≤ f
  rear : ∀ j, l ≤ j → j ≤ r → ‖transfer M r j‖ ≤ g
  middle : ∀ i ≤ r, ∀ j, l ≤ j → j ≤ i → ‖transfer M i j‖ ≤ u

namespace Cell

theorem single (i : Fin n) :
    Cell M i.val (i.val+1) (max 1 ‖M i‖) (max 1 ‖M i‖) (max 1 ‖M i‖) := by
  have p (a : ℕ) (ha : a ≤ i.val+1) (b : ℕ) (hb : i.val ≤ b) (h : b ≤ a) :
      ‖transfer M a b‖ ≤ max 1 ‖M i‖ := by
    rcases h.eq_or_lt with rfl | h'
    · rw [transfer_self]
      exact (ContinuousLinearMap.norm_id_le).trans (le_max_left _ _)
    · have e : transfer M (i.val+1) i.val = M i := by
        ext v
        rw [transfer_step, transfer_self, if_neg (by omega)]
        simp
      rw [show a = i.val+1 by omega, show b = i.val by omega, e]
      exact le_max_right _ _
  exact ⟨by omega, fun _ hl hr => p _ hr _ le_rfl hl,
    fun _ hl hr => p _ le_rfl _ hl hr, p⟩

variable {M} {l m r : ℕ} {f g u h k v : ℝ}

private theorem bound_via {a b c : ℕ} {x y : ℝ}
    (hc : c ≤ b) (ha : b ≤ a) (hx : ‖transfer M a b‖ ≤ x)
    (hy : ‖transfer M b c‖ ≤ y) : ‖transfer M a c‖ ≤ x*y := by
  have e : transfer M a c = (transfer M a b).comp (transfer M b c) := by
    ext w
    exact (via M ha hc w).symm
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

/-- Every subword either stays on one side or factors at the cut. -/
theorem join (a : Cell M l m f g u) (b : Cell M m r h k v) :
    Cell M l r (max f (h*‖transfer M m l‖))
      (max k (‖transfer M r m‖*g)) (max (max u v) (h*g)) where
  order := a.order.trans b.order
  front i hl hr := by
    rcases le_total i m with hi | hi
    · exact (a.front i hl hi).trans (le_max_left _ _)
    · exact (bound_via a.order hi (b.front i hi hr) le_rfl).trans (le_max_right _ _)
  rear j hl hr := by
    rcases le_total m j with hj | hj
    · exact (b.rear j hj hr).trans (le_max_left _ _)
    · exact (bound_via hj b.order le_rfl (a.rear j hl hj)).trans (le_max_right _ _)
  middle i hr j hl hj := by
    rcases le_total i m with hi | hi
    · exact (a.middle i hi j hl hj).trans ((le_max_left _ _).trans (le_max_left _ _))
    rcases le_total m j with hm | hm
    · exact (b.middle i hr j hm hj).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact (bound_via hm hi (b.front i hi hr) (a.rear j hl hm)).trans (le_max_right _ _)

theorem cap (a : Cell M l r f g u) (hf : f ≤ h) (hg : g ≤ k) (hu : u ≤ v) :
    Cell M l r h k v :=
  ⟨a.order, fun i hl hr => (a.front i hl hr).trans hf,
    fun j hl hr => (a.rear j hl hr).trans hg,
    fun i hr j hl hj => (a.middle i hr j hl hj).trans hu⟩

end Cell

end LengthGrowth.RotatingFront.Matching.Chain
#print axioms LengthGrowth.RotatingFront.Matching.Chain.Cell.single
#print axioms LengthGrowth.RotatingFront.Matching.Chain.Cell.join

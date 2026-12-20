import SolitonClassification.Limits.ExponentialConstraint

/-! # Gluing local bounds on increments with an arbitrarily small additive loss -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Averaging
variable {ι E : Type} [NormedAddCommGroup E]
  {l : Filter ι} {f : ι → ℝ → E}

def Controlled (l : Filter ι) (f : ι → ℝ → E) (δ a b : ℝ) :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n in l, ‖f n b-f n a‖≤δ*(b-a)+ε

theorem Controlled.chain {δ a b c : ℝ} (i : Controlled l f δ a b)
    (j : Controlled l f δ b c) : Controlled l f δ a c := by
  intro ε p
  filter_upwards [i (ε/2) (by positivity),j (ε/2) (by positivity)] with n r t
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f n b) _).trans (by linarith only [r,t])

theorem glue {δ a b : ℝ} (s : a≤b)
    (v : ∀ x∈Icc a b, ∃ r : ℝ, 0<r ∧ ∀ y z, y≤z →
      dist y x<r → dist z x<r → Controlled l f δ y z) : Controlled l f δ a b := by
  choose r p h using fun x : Icc a b => v x x.property
  let c (x : Icc a b) := Metric.ball x (r x)
  have cover : (univ : Set (Icc a b)) ⊆ ⋃ x, c x :=
    fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self (p x)⟩
  obtain ⟨t,i,m,⟨k,e⟩,j⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc s (fun _ => Metric.isOpen_ball) cover
  have w (n : ℕ) : Controlled l f δ a (t n) := by
    induction n with
    | zero =>
      rw [i]
      intro ε hp
      exact Eventually.of_forall fun _ => by simpa using hp.le
    | succ n ih =>
      obtain ⟨x,u⟩ := j n
      have d := m (Nat.le_succ n)
      exact ih.chain (h x _ _ d (u (left_mem_Icc.mpr d)) (u (right_mem_Icc.mpr d)))
  exact e k le_rfl ▸ w k

end Averaging

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Averaging.Controlled.chain
#print axioms ClosedSimilarity.Limits.Selected.Averaging.glue

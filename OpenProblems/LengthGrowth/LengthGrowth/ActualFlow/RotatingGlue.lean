import LengthGrowth.ActualFlow.RotatingVolterra

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Matching
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E}

theorem join_step (p y : ℝ → E) (endpt : p 1 = y 0)
    (dp : ∀ t ∈ I, HasDerivAt p (F (p t)) t)
    (dy : ∀ t, 0 ≤ t → HasDerivAt y (F (y t)) t) :
    ∃ z : ℝ → E, (∀ t, 0 ≤ t → HasDerivAt z (F (z t)) t) ∧
      (∀ t ∈ I, z t = p t) ∧ ∀ t, 0 ≤ t → z (1+t) = y t := by
  let z (t : ℝ) := if t ≤ 1 then p t else y (t-1)
  have left (t : ℝ) (ht : t ≤ 1) : z t = p t := if_pos ht
  have right (t : ℝ) (ht : 1 ≤ t) : z t = y (t-1) := by
    rcases ht.eq_or_lt with rfl|h
    · simp [z,endpt]
    · exact if_neg h.not_ge
  have dl (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt z (F (z t)) (Iic 1) t := by
    rw [left t ht.2]
    exact (dp t ht).hasDerivWithinAt.congr_of_mem left ht.2
  have dr (t : ℝ) (ht : 1 ≤ t) : HasDerivWithinAt z (F (z t)) (Ici 1) t := by
    rw [right t ht]
    have h : HasDerivAt (fun x : ℝ => y (x-1)) (F (y (t-1))) t := by
      apply ((dy _ (sub_nonneg.mpr ht)).scomp t ((hasDerivAt_id' t).sub_const 1)).congr_deriv
      rw [one_smul]
    exact h.hasDerivWithinAt.congr_of_mem right ht
  refine ⟨z,?_,fun t ht => left t ht.2,?_⟩
  · intro t ht
    rcases lt_trichotomy t 1 with h|h|h
    · exact (dl t ⟨ht,h.le⟩).hasDerivAt (Iic_mem_nhds h)
    · subst t
      apply ((dl 1 ⟨ht,le_rfl⟩).union (dr 1 le_rfl)).hasDerivAt
      rw [Iic_union_Ici]
      exact univ_mem
    · exact (dr t h.le).hasDerivAt (Ici_mem_nhds h)
  · intro t ht
    rw [right (1+t) (by linarith),add_sub_cancel_left]

/-- Glue any finite chain of exact slabs to a half-line solution. At the
nodes the one-sided derivatives agree because the vector field is autonomous. -/
theorem join_chain {n : ℕ} (u : Fin (n+1) → E) (p : Fin n → ℝ → E)
    (hp : ∀ i, p i 0 = u i.castSucc ∧ p i 1 = u i.succ ∧
      ∀ t ∈ I, HasDerivAt (p i) (F (p i t)) t)
    (y : ℝ → E) (hy : y 0 = u (Fin.last n))
    (dy : ∀ t, 0 ≤ t → HasDerivAt y (F (y t)) t) :
    ∃ z : ℝ → E, z 0 = u 0 ∧ (∀ t, 0 ≤ t → HasDerivAt z (F (z t)) t) ∧
      (∀ i : Fin n, ∀ t ∈ I, z ((i.val:ℝ)+t) = p i t) ∧
      ∀ t, 0 ≤ t → z ((n:ℝ)+t) = y t := by
  induction n with
  | zero =>
    exact ⟨y,hy,dy,fun i => Fin.elim0 i,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,da,sa,ta⟩ := ih (fun i => u i.succ) (fun i => p i.succ)
      (fun i => hp i.succ) hy
    have e : p 0 1 = a 0 := (hp 0).2.1.trans ha.symm
    obtain ⟨z,dz,sz,tz⟩ := join_step (p 0) a e (hp 0).2.2 da
    refine ⟨z,(sz 0 ⟨le_rfl,zero_le_one⟩).trans (hp 0).1,dz,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro t ht
        simpa only [Fin.val_zero,Nat.cast_zero,zero_add] using sz t ht
      · intro t ht
        rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_comm (j.val:ℝ) 1,add_assoc,
          tz _ (add_nonneg (by positivity) ht.1)]
        exact sa j t ht
    · intro t ht
      rw [Nat.cast_succ,add_comm (n:ℝ) 1,add_assoc,tz _ (by positivity)]
      exact ta t ht

end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.join_chain

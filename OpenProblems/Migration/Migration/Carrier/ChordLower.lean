import Migration.Carrier.ChordComparison

/-! # A uniform chord to parameter lower bound for the wave and the slow curve -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Chord
variable {E : Type} [TopologicalSpace E] {Y Z : E → ℝ → ℂ} {D : ℝ}
  {s t r h : ℝ} {i : E}

variable [CompactSpace E] [Nonempty E]

theorem Family.lower (u : Family Y Z D) :
    ∃ m : ℝ, 0 < m ∧ ∀ i s, ∀ h ∈ Icc 0 D, m*h ≤ ‖Y i (s+h) - Y i s‖ := by
  obtain ⟨b,δ,p,d,j⟩ := u.small
  let a := min δ D
  have q : 0 < a := lt_min d u.pos
  let F := fun z : E × ℝ × ℝ => ‖Y z.1 (z.2.1+z.2.2) - Y z.1 z.2.1‖
  have c : Continuous F :=
    ((u.cy.comp (continuous_fst.prodMk (continuous_snd.fst.add continuous_snd.snd))).sub
      (u.cy.comp (continuous_fst.prodMk continuous_snd.fst))).norm
  obtain ⟨v,r,k⟩ := (isCompact_univ.prod (cell_compact.prod
    (isCompact_Icc (a := a) (b := D)))).exists_isMinOn
      ⟨(Classical.arbitrary E,0,D),mem_univ _,left_mem,right_mem_Icc.mpr (min_le_right _ _)⟩
      c.continuousOn
  have l : 0 < F v := norm_pos_iff.mpr (sub_ne_zero.mpr
    (u.short v.1 v.2.1 _ ⟨q.trans_le r.2.2.1,r.2.2.2⟩))
  refine ⟨min b (F v/D),lt_min p (div_pos l u.pos),fun i s h m => ?_⟩
  rcases le_total h δ with e|e
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) m.1).trans (j i s h ⟨m.1,e⟩)
  obtain ⟨t,g,w⟩ := (u.chord_period i h).exists_mem_Ico period_pos s 0
  rw [zero_add] at g
  rw [show Y i (s+h)-Y i s = Y i (t+h)-Y i t from w]
  apply le_trans _ (show F v ≤ F (i,t,h) from k
    ⟨mem_univ _,Ico_subset_Icc_self g,le_trans (min_le_left _ _) e,m.2⟩)
  exact (mul_le_mul (min_le_right _ _) m.2 m.1 (div_pos l u.pos).le).trans_eq
    (div_mul_cancel₀ _ u.pos.ne')

omit [CompactSpace E] [Nonempty E] in
theorem wave_lower (p : 0 < D) :
    ∃ m : ℝ, 0 < m ∧ ∀ s, ∀ h ∈ Icc 0 D, m*h ≤ ‖wave (s+h) - wave s‖ := by
  have a : Family (fun _ : Unit => wave) (fun _ => T) D := by
    refine ⟨p,wave_smooth.continuous.comp continuous_snd,T_smooth.continuous.comp continuous_snd,
      fun _ => wave_d,fun _ s => norm_pos_iff.mp (by rw [T_norm]; norm_num),
      fun _ => T_period,?_,?_⟩
    · intro _ t s
      simp only [add_right_comm s (2*π) t,wave_advance,add_sub_add_right_eq_sub]
    intro _ s h r
    exact wave_injective.ne (by linarith [r.1])
  obtain ⟨m,q,u⟩ := a.lower
  exact ⟨_,q,u ()⟩

end Chord

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chord.Family.lower
#print axioms MigrationGeometry.Carrier.Chord.wave_lower

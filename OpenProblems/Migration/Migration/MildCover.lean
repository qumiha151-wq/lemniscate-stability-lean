import Migration.KernelFinal

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes AngularPiece
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {i j : ℕ} {s a T : ℝ}

private theorem in_panel (p : Panel) (ha : a ∈ Icc 0 p.S) (ht : T ∈ Icc (p.t 0) (p.t a)) :
    ∃ v ∈ Icc 0 p.S, v ≤ a ∧ p.t v = T := by
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc ha.1 p.st.continuous.continuousOn ht
  exact ⟨v,⟨hv.1,hv.2.trans ha.2⟩,hv.2,eq⟩

/-- Closed panels cover every observation up to the selected launch,
including the shared endpoints. -/
theorem Plan.cover_age (p : Plan P k) (hj : j ≤ 453) (ha : a ∈ Icc 0 (P j).S)
    (hT : T ∈ Icc 0 ((P j).t a)) :
    ∃ i ≤ j, ∃ s ∈ Icc 0 (P i).S, (i = j → s ≤ a) ∧ (P i).t s = T := by
  induction j generalizing a with
  | zero =>
    obtain ⟨s,hs,w,e⟩ := in_panel (P 0) ha (T := T) (by rw [p.zero]; exact hT)
    exact ⟨0,le_rfl,s,hs,fun _ => w,e⟩
  | succ j ih =>
    by_cases enter : (P (j+1)).t 0 ≤ T
    · obtain ⟨s,hs,w,e⟩ := in_panel (P (j+1)) ha (T := T) ⟨enter,hT.2⟩
      exact ⟨j+1,le_rfl,s,hs,fun _ => w,e⟩
    · have ht : T ≤ (P j).t (P j).S := by
        rw [(p.joins j (by omega)).time]
        exact (lt_of_not_ge enter).le
      obtain ⟨i,hi,s,hs,_,e⟩ := ih (by omega) (P j).final_mem ⟨hT.1,ht⟩
      exact ⟨i,by omega,s,hs,by omega,e⟩

theorem Plan.age_le (p : Plan P k) (hi : i ≤ j) (hj : j ≤ 453)
    (hs : s ∈ Icc 0 (P i).S) (ha : a ∈ Icc 0 (P j).S) (w : i = j → s ≤ a) :
    (P i).t s ≤ (P j).t a := by
  rcases hi.eq_or_lt with e|l
  · subst i
    exact ((P j).monotone (p.clocks j hj)).monotoneOn hs ha (w rfl)
  cases j with
  | zero => omega
  | succ n =>
    have m := p.ordered (show i ≤ n by omega) (by omega) hs
    rw [(p.joins n (by omega)).time] at m
    exact m.trans (((P _).monotone (p.clocks _ hj)).monotoneOn (P _).start ha ha.1)

theorem Plan.radius_cap (p : Plan P k)
    (upper : ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, (P i).ρ s ≤ 15)
    (hj : j ≤ 453) (ha : a ∈ Icc 0 (P j).S) (safe : Safe P j a)
    (hT : T ∈ Icc 0 ((P j).t a)) :
    (P j).measureAt a T ≤ period * 16 := by
  obtain ⟨i,hi,s,hs,w,rfl⟩ := p.cover_age hj ha hT
  have gap := safe i hi s hs w
  rw [(P i).measureAt_eq s le_rfl,sub_self] at gap
  have up := ((P i).upper_launch hs).trans
    (mul_le_mul_of_nonneg_left (upper i (hi.trans hj) s hs) period_pos.le)
  have per : 6 < period := by unfold period; linarith only [Real.pi_gt_three]
  linarith only [up,per,(abs_lt.mp gap).2]

theorem archive_upper {F : ℕ → AngularPiece} (h : AllPass F) :
    ∀ i ≤ 453, ∀ s ∈ Icc 0 (panels F 453 i).S, (panels F 453 i).ρ s ≤ 15 := by
  intro i hi s hs
  apply (h.upper hi hs).trans
  have lower : 69/80 ≤ 1-((Twin.row i).E.peak+1/100)/4 := by
    linarith only [Twin.row_peak hi]
  unfold Cubic.cap
  rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le (by norm_num) lower) 4)]
  linarith only [pow_le_pow_left₀ (by norm_num) lower 4]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.cover_age
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.age_le
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.radius_cap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.archive_upper

import Migration.ContinuationPath

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


theorem nonincrease {f : ℝ → ℝ} {a b : ℝ} (ab : a≤b) (c : ContinuousOn f (Icc a b))
    (d : ∀ x ∈ Ioo a b, ∃ r ≤ (0:ℝ), HasDerivAt f r x) : f b ≤ f a := by
  have h : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) c
    · rw [interior_Icc]
      intro x hx
      obtain ⟨r,_,dr⟩ := d x hx
      exact dr.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨r,hr,dr⟩ := d x hx
      exact dr.deriv.trans_le hr
  exact h ⟨le_rfl,ab⟩ ⟨ab,le_rfl⟩ ab

theorem control_above {f : ℝ → ℝ} {a b M : ℝ} (ab : a≤b) (c : Continuous f)
    (start : f a ≤ M) (d : ∀ x ∈ Ioo a b, M < f x → ∃ r ≤ (0:ℝ), HasDerivAt f r x) :
    f b ≤ M := by
  let S := Icc a b ∩ f ⁻¹' Iic M
  have K : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage c)
  obtain ⟨t,ht,last⟩ := K.exists_isMaxOn (show S.Nonempty from ⟨a,⟨le_rfl,ab⟩,start⟩)
    (continuous_id.continuousOn)
  apply le_trans _ (show f t≤M from ht.2)
  apply nonincrease ht.1.2 c.continuousOn
  intro u hu
  apply d u ⟨ht.1.1.trans_lt hu.1,hu.2⟩
  by_contra! low
  exact hu.1.not_ge (last (show u ∈ S from ⟨⟨ht.1.1.trans hu.1.le,hu.2.le⟩,low⟩))

/-- Physical time corresponding to the native parameter. -/
def runTime (r : ℝ) (θ : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in (0:ℝ)..t, radiusFromPhase r θ x ^ 4

@[simp] theorem runTime_zero (r : ℝ) (θ : ℝ → ℝ → ℝ) : runTime r θ 0=0 := by simp [runTime]

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem PhasePath.clock_rate (p : PhasePath h θ) (r t : ℝ) :
    HasDerivAt (runTime r θ) (radiusFromPhase r θ t ^ 4) t :=
  (((p.r_cont r).pow 4).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem PhasePath.clock_cont (p : PhasePath h θ) (r : ℝ) : Continuous (runTime r θ) :=
  continuous_iff_continuousAt.mpr (fun t => (p.clock_rate r t).continuousAt)

theorem PhasePath.clock_mono (p : PhasePath h θ) (r : ℝ) : Monotone (runTime r θ) := by
  apply monotone_of_deriv_nonneg (fun t => (p.clock_rate r t).differentiableAt)
  intro x
  rw [(p.clock_rate r x).deriv]
  positivity

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.control_above
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.clock_mono

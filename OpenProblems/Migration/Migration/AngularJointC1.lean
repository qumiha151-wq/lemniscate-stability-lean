import Migration.RestartMaterialPrimitive

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery

/-- Continuous spatial and time partials on an open strip give a joint first
derivative there; no continuation to negative time is required. -/
theorem joint_one_of_partials {J : Set ℝ} (o : IsOpen J)
    (f v w : ℝ → ℝ → ℝ)
    (cv : ContinuousOn (Function.uncurry v) (J ×ˢ (univ : Set ℝ)))
    (cw : ContinuousOn (Function.uncurry w) (J ×ˢ (univ : Set ℝ)))
    (dt : ∀ t ∈ J, ∀ s, HasDerivAt (fun u => f u s) (v t s) t)
    (ds : ∀ t ∈ J, ∀ s, HasDerivAt (f t) (w t s) s) :
    ContDiffOn ℝ 1 (Function.uncurry f) (J ×ˢ (univ : Set ℝ)) := by
  let A := fun z : ℝ×ℝ => v z.1 z.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    w z.1 z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  let E := fun a : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight a
  have ec : Continuous E := (show ContDiff ℝ 1 E from contDiff_const.smulRight contDiff_id).continuous
  have d (z : ℝ×ℝ) (hz : z∈J ×ˢ (univ : Set ℝ)) : HasFDerivAt (Function.uncurry f) (A z) z := by
    have n := (o.prod isOpen_univ).mem_nhds hz
    have da : ∀ᶠ u : ℝ×ℝ in 𝓝 z, HasFDerivAt (fun t => f t u.2) (E (v u.1 u.2)) u.1 := by
      filter_upwards [n] with u hu
      exact (dt _ hu.1 _).hasFDerivAt
    have db : ∀ᶠ u : ℝ×ℝ in 𝓝 z, HasFDerivAt (f u.1) (E (w u.1 u.2)) u.2 := by
      filter_upwards [n] with u hu
      exact (ds _ hu.1 _).hasFDerivAt
    have p := hasStrictFDerivAt_uncurry_coprod (f:=f) (f₁:=fun t s => E (v t s))
      (f₂:=fun t s => E (w t s)) da db (ec.continuousAt.comp (cv.continuousAt n))
      (ec.continuousAt.comp (cw.continuousAt n))
    apply p.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    change u.1*v z.1 z.2+u.2*w z.1 z.2=v z.1 z.2*u.1+w z.1 z.2*u.2
    ring
  rw [show (1 : WithTop ℕ∞) = 0+1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen (o.prod isOpen_univ)]
  refine ⟨fun z hz => (d z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
  have ca : ContinuousOn A (J ×ˢ (univ : Set ℝ)) :=
    (cv.smul continuousOn_const).add (cw.smul continuousOn_const)
  exact contDiffOn_zero.mpr (ca.congr (fun z hz => (d z hz).fderiv))

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.joint_one_of_partials

import Migration.LabelRaw

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open Flow GeometricRate PhysicalModes Evolution
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem defect_continuous {I : Set ℝ} (D : SmoothPeriodicImmersion I)
    {S : ℝ} (sub : Icc 0 S ⊆ I) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 S)) :
    ContinuousOn (fun s => defectMass D.position (c s) s) (Icc 0 S) := by
  let slab := Icc 0 S ×ˢ uIcc (0:ℝ) period
  have inside : slab ⊆ I ×ˢ (univ : Set ℝ) := fun _ h => ⟨sub h.1,mem_univ _⟩
  have cc : ContinuousOn (fun z : ℝ × ℝ => c z.1) slab :=
    hc.comp continuousOn_fst (fun _ h => h.1)
  have n := (D.velocity_joint_smooth.inner ℝ D.normal_joint_smooth).continuousOn.mono inside
  have f := D.force_joint_smooth.continuousOn.mono inside
  have v := D.speed_joint_smooth.continuousOn.mono inside
  exact continuousOn_intervalIntegral_on_closed_slab
    (F:=fun s x => (defect D.position (c s) s x)^2 * speed (D.position s) x)
    (((n.sub (cc.mul f)).pow 2).mul v)

/-- Regularity of the projected family is needed only along the compact
parameter segment. Both strict inequalities define an open neighbourhood. -/
theorem raw_continuous {f : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ} {b : ℝ → ℂ}
    (sf : ContDiff ℝ ∞ (Function.uncurry f)) (sr : ContDiff ℝ ∞ ρ)
    (sb : ContDiff ℝ ∞ b) (pf : ∀ s, Function.Periodic (f s) period)
    {S : ℝ} (hp : ∀ s ∈ Icc 0 S, 0 < ρ s)
    (small : ∀ s ∈ Icc 0 S, ‖centreDir f s‖ < 1)
    {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 S)) :
    ContinuousOn (fun s => rawMass f ρ b (c s) s) (Icc 0 S) ∧
      ∀ s ∈ Icc 0 S, 0 ≤ rawMass f ρ b (c s) s := by
  obtain ⟨sc,sy,_,py,vel⟩ := raw_properties sf sr sb pf
  let I := {s | 0 < ρ s} ∩ {s | ‖centreDir f s‖ < 1}
  have oi : IsOpen I :=
    (isOpen_lt continuous_const sr.continuous).inter (isOpen_lt sc.continuous.norm continuous_const)
  have sub : Icc 0 S ⊆ I := fun s hs => ⟨hp s hs,small s hs⟩
  have reg (s : ℝ) (hs : s ∈ I) (x : ℝ) : deriv (rawCurve f ρ b s) x ≠ 0 := by
    rw [(vel s x).deriv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs.1))
      (norm_pos_iff.mp (factor_pos hs.2 _))
  let D : SmoothPeriodicImmersion I :=
    ⟨oi,period,period_pos,rawCurve f ρ b,sy.contDiffOn,fun s _ => py s,reg⟩
  constructor
  · apply (defect_continuous D sub hc).congr
    exact fun s hs => (raw_defect sf sr sb pf (hp s hs) (small s hs) (c s)).symm
  · intro s hs
    exact intervalIntegral.integral_nonneg_of_forall period_pos.le
      (fun _ => mul_nonneg (sq_nonneg _) (mul_nonneg (hp s hs).le (norm_nonneg _)))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.raw_continuous

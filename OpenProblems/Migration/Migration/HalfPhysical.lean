import Migration.HalfSmoothing

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Flow Evolution
open Flow.SmoothPeriodicImmersion

variable {γ : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
  {B : Members} {A : ℝ → ℝ → ℝ → ℝ} {s c H : ℝ} {θ : ℝ → ℝ → ℝ}

theorem angular_iterated (u : ℝ → ℝ) (m : ℕ) : angularJet u m = iteratedDeriv m u := by
  induction m with
  | zero => rw [angularJet,iteratedDeriv_zero]
  | succ m ih => rw [angularJet,iteratedDeriv_succ,ih]

theorem position_jets {d : ℝ} {u : ℝ → ℝ → ℝ}
    (sm : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi d ×ˢ (univ : Set ℝ))) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => iteratedDeriv m (u w.1) w.2) (Ioi d ×ˢ univ) := by
  induction m with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact sm
  | succ m ih =>
    let U := Ioi d ×ˢ (univ : Set ℝ)
    have op : IsOpen U := isOpen_Ioi.prod isOpen_univ
    let F := fun w : ℝ × ℝ => iteratedDeriv m (u w.1) w.2
    have D : ContDiffOn ℝ ∞ (fun w => fderiv ℝ F w ((0:ℝ),1)) U :=
      (ih.fderiv_of_isOpen op (by simp)).clm_apply contDiffOn_const
    apply D.congr
    intro w hw
    have p : DifferentiableAt ℝ F w :=
      (ih.differentiableOn (by simp) w hw).differentiableAt (op.mem_nhds hw)
    rw [iteratedDeriv_succ]
    exact (p.hasFDerivAt.comp_hasDerivAt w.2
      ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id' w.2))).deriv

theorem response_regular (p : Evolution γ ρ f B A) (s c : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (response B c s t) ∧
    Function.Periodic (response B c s t) PhysicalModes.period := by
  obtain ⟨C,sm,_,_,per,eq⟩ := p.response_family s c (half_pos ht)
  have h : t ∈ Ioi (t/2) := half_lt_self ht
  let D := materialLaunchSlice C isOpen_univ sm h PhysicalModes.period_pos (fun a _ => per a t h)
  rw [← (eq t h).2.2]
  exact ⟨D.frameNormal_smooth (mem_univ s),D.frameNormal_periodic (mem_univ s)⟩

theorem response_jets (p : Evolution γ ρ f B A) (s c : ℝ) {d : ℝ} (hd : 0 < d) (m : ℕ) :
    ContinuousOn (fun w : ℝ × ℝ => iteratedDeriv m (response B c s w.1) w.2)
      (Ioi d ×ˢ univ) := by
  obtain ⟨C,sm,_,_,_,eq⟩ := p.response_family s c hd
  have smooth := launchNormal_joint_smooth C isOpen_univ sm (mem_univ s)
  apply (position_jets (u:=launchNormal C s) smooth m).continuousOn.congr
  intro w hw
  dsimp only
  rw [(eq w.1 hw.1).2.2]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.angular_iterated
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.position_jets
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.response_regular
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.response_jets

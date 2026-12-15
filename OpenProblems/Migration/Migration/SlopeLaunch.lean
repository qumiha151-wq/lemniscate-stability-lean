import Migration.SlopeShift
import Migration.SlopeTrace

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- An initial projection test on the reference alone. -/
def CloseLaunch (P : ℕ → Panel) (k : ℕ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S,
    Shifted (fun x => iteratedDeriv 1 ((P i).initialPhase s) x / k i) (u i s) (2/10^6)

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

theorem trace_initial (D : Panel) (r a : ℝ) :
    D.traceAt r (D.t a) a = fun x => iteratedDeriv 1 (D.initialPhase a) x / r := by
  obtain ⟨H,b,θ,h⟩ := native_history (D:=D) (a:=a) (le_refl (D.t a))
  have op := h.view 0 ⟨le_rfl,h.end_mem.1⟩
  rw [remaining,runTime_zero,sub_zero,h.launch] at op
  exact funext (op.curve r)

theorem Wide.self_near (d : Wide P k u) (hi : i ≤ 453) (hs : s ∈ Icc 0 (P i).S) :
    Nearby (P i) (u i s) (k i) (k i) s := by
  have kp := zero_lt_one.trans_le (d.scales.roots i hi).1
  exact d.adjacent i hi s hs i hi s hs le_rfl (by
    rw [sub_self]; exact mul_nonneg (by norm_num) (span_pos kp).le)

theorem Wide.periodic (d : Wide P k u) (hi : i ≤ 453) (hs : s ∈ Icc 0 (P i).S) :
    Function.Periodic (u i s) period := by
  have kp := zero_lt_one.trans_le (d.scales.roots i hi).1
  obtain ⟨q,t,e⟩ := (d.self_near hi hs).model 0 ⟨le_rfl,period_pos.le⟩
  intro x
  apply mul_left_cancel₀ kp.ne'
  have eq := periodic_jet t.per 1 x
  simpa only [e,add_zero] using eq

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.trace_initial
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Wide.self_near
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Wide.periodic

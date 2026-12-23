import Migration.Carrier.Collar.SmoothTraces
import Migration.Carrier.Ordinary.ClosedCurveFlow

/-! # Smooth right traces for the free elastic velocity in physical time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Collar

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery Ordinary
variable {h a b t S x : ℝ} {j : ℕ} {θ u : ℝ → ℝ → ℝ} {γ : ℝ → ℂ}
  {X Y : ℝ → ℝ → ℂ}

theorem trace_average (d : RightJets h j u) :
    RightJets h j (fun t _ => AngleRecovery.average (u t)) :=
  (d.integral.at_point period).div_const period

theorem trace_stress (d : RightJets h j θ) :
    RightJets h j (fun t => AngleRecovery.stress (θ t)) :=
  ((RightJets.jet d 2).pow 2).sub (((RightJets.jet d 1).pow 4).div_const 2)

theorem trace_flux (d : RightJets h j θ) :
    RightJets h j (fun t => integralStress (θ t)) :=
  ((trace_stress d).sub (trace_average (trace_stress d))).integral

theorem trace_angle (d : RightJets h j θ) :
    RightJets h j (fun t => AngleRecovery.phaseRate (θ t)) :=
  ((RightJets.neg (RightJets.jet d 4)).sub
    (((RightJets.const h j (5/2:ℝ)).mul ((RightJets.jet d 1).pow 2)).mul (RightJets.jet d 2))).add
    ((RightJets.jet d 1).mul ((trace_flux d).sub (trace_average (trace_flux d))))

theorem trace_tangent (d : RightJets h j θ) :
    RightJets h j (fun t => tangentRate (θ t)) :=
  ((trace_flux d).sub (trace_average (trace_flux d))).sub ((RightJets.jet d 1).mul (RightJets.jet d 2))

theorem trace_normal (d : RightJets h j θ) :
    RightJets h j (fun t => normalRate (θ t)) :=
  RightJets.neg ((RightJets.jet d 3).add (((RightJets.jet d 1).pow 3).div_const 2))

theorem trace_direction (d : RightJets h j θ) :
    RightJets h j (fun t x => direction (θ t x)) :=
  d.map direction fun _ _ =>
    (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const).cexp

theorem trace_velocity (d : RightJets h j θ) :
    RightJets h j (fun t => AngleRecovery.velocity (θ t)) :=
  ((trace_tangent d).smul (trace_direction d)).add
    ((trace_normal d).smul ((trace_direction d).map (fun x => Complex.I*x)
      fun _ _ => contDiffAt_const.mul contDiffAt_id))

variable (A : Journey γ)

theorem state_traces (j : ℕ) :
    RightJets A.H j A.angle ∧ RightJets A.H j (fun t _ => A.speed t) := by
  have s : Spatial A.angle := A.angle_slab
  have d : Spatial (fun t _ => A.speed t) :=
    fun _ _ _ => ArcGauge.slab_fixed (A.speed_cont.comp continuous_subtype_val)
  induction j with
  | zero => exact ⟨s,d⟩
  | succ j ih =>
    obtain ⟨v,w⟩ := ih
    have f := (w.pow 4).inv (fun t _ => pow_ne_zero _ (A.pos t).ne')
    exact ⟨RightJets.gain s (fun _ i => A.angle_rate i) (f.mul (trace_angle v)),
      RightJets.gain d (fun _ i _ => A.speed_rate i)
        (f.mul (w.neg.mul (trace_average (trace_stress v))))⟩

theorem speed_traces (j : ℕ) : RightJets A.H j A.rate := by
  obtain ⟨c,w⟩ := state_traces A j
  exact ((w.pow 4).inv (fun t _ => pow_ne_zero _ (A.pos t).ne')).smul
    (w.smul (trace_velocity c))

theorem extension (hp : 0 < A.H) :
    ∃ F : ℝ → ℝ → ℂ, (∀ t, Function.Periodic (F t) period) ∧
      (∀ t ∈ Ico 0 A.H, F t = A.curve t) ∧
      (∀ t < A.H, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)) ∧
      ∀ t ∈ Ico 0 A.H, ∀ x, HasDerivAt (fun u => F u x) (A.rate t x) t :=
  RightJets.extend hp PhysicalModes.period_pos (fun _ i => A.cycle ⟨i.1,i.2.le⟩)
    A.slab (fun _ i => A.rate_d i) (speed_traces A)

end

/-! ## The velocity prescribed at time zero has the elastic normal component -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery Ordinary
variable {h a b t S x : ℝ} {j : ℕ} {θ u : ℝ → ℝ → ℝ} {γ : ℝ → ℂ}
  {X Y : ℝ → ℝ → ℂ}

open Modulation
variable (A : Journey γ)

theorem project (c : ∀ x, deriv γ x ≠ 0) (x a : ℝ) :
    defect γ x (a • Flow.tangent γ x - Flow.force γ x • Flow.normal γ x) = 0 := by
  have p := Flow.tangent_unit c x
  have y : inner ℝ (Flow.normal γ x) (Flow.tangent γ x) = 0 := by
    rw [Flow.normal,normal_pair,Complex.conj_mul',p,Complex.ofReal_one,one_pow,Complex.one_im]
  have u : ‖Flow.normal γ x‖ = 1 := by rw [Flow.normal,norm_mul,p,Complex.norm_I,one_mul]
  rw [defect,inner_sub_right,real_inner_smul_right,real_inner_smul_right,y,
    real_inner_self_eq_norm_sq,u]
  ring

/-- The formula for the initial velocity follows directly from the spatial frame.
It does not require a previously constructed left time derivative. -/
theorem prescribed (t x : ℝ) :
    A.rate t x = A.drift t x • Flow.tangent (A.curve t) x -
      Flow.force (A.curve t) x • Flow.normal (A.curve t) x := by
  have p : Flow.tangent (A.curve t) x = direction (A.angle t x) ∧
      normalRate (A.angle t) x = -A.speed t ^ 3 * Flow.force (A.curve t) x :=
    A.frame.reconstructed_frame A.base (t:=A.time t) (A.pos t) x
  change (A.speed t ^ 4)⁻¹ • (A.speed t • AngleRecovery.velocity (A.angle t) x) =
    (tangentRate (A.angle t) x/A.speed t^3) • Flow.tangent (A.curve t) x -
      Flow.force (A.curve t) x • Flow.normal (A.curve t) x
  rw [AngleRecovery.velocity,p.2,Flow.normal,p.1,smul_add,smul_add,smul_smul,smul_smul,
    smul_smul,smul_smul,sub_eq_add_neg,←neg_smul]
  congr 2 <;> field_simp [(A.pos t).ne']

end

end Collar

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Collar.extension
#print axioms MigrationGeometry.Carrier.Collar.speed_traces
#print axioms MigrationGeometry.Carrier.Collar.prescribed

import Migration.Carrier.AffineCell.PhysicalAngle
import Migration.ContinuationPhysical
import Migration.Carrier.ProjectedVelocity

/-! # Affine displacement, initial trace and the physical elastic law -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AffineCell

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r h t P D a b x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

namespace Run
variable (A : Run P)

def base (z : ℂ) := movingBase z 0 (radiusFromPhase A.r A.θ) A.θ

def curve (z : ℂ) (t : ℝ) :=
  positionFromPhase (A.base z) (radiusFromPhase A.r A.θ) A.θ (A.time t)

def field (t x : ℝ) := A.speed t • direction (A.angle t x)

theorem field_cont : Continuous (Function.uncurry A.field) := by
  have c := (A.valid 0).cont.comp
    ((A.time.continuous.comp continuous_fst).prodMk continuous_snd)
  exact (A.speed_cont.comp continuous_fst).smul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp c).mul continuous_const))

theorem vector_cont (t : ℝ) : Continuous (A.field t) :=
  A.field_cont.comp (f:=fun x => (t,x)) (continuous_const.prodMk continuous_id)

theorem field_slab (a b : ℝ) (j : ℕ) : ArcGauge.Slab a b j A.field := by
  have u : ArcGauge.Slab a b j (fun t _ => A.speed t) :=
    ArcGauge.slab_fixed (A.speed_cont.comp continuous_subtype_val)
  exact u.smul ((A.angle_slab a b j).map (H:=direction) fun _ _ _ =>
    (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const).cexp)

theorem base_d (z : ℂ) (s : ℝ) : HasDerivAt (A.base z)
    ((radiusFromPhase A.r A.θ s : ℂ) * AngleRecovery.velocity (A.θ s) 0) s := by
  have p := A.valid 0
  have c := (radial_quantities _ A.r p.cont (p.joint 1) (p.joint 2) (p.joint 3)).2.2
  exact (c.integral_hasStrictDerivAt (a:=0) (b:=s)).hasDerivAt.const_add _

theorem formula (z : ℂ) (t x : ℝ) :
    A.curve z t x = A.base z (A.time t) + ∫ y in (0:ℝ)..x, A.field t y := by
  simp only [curve,positionFromPhase,density,field,Complex.real_smul,speed,angle]

theorem curve_cont (z : ℂ) : Continuous (Function.uncurry (A.curve z)) := by
  have v : Continuous (A.base z) :=
    continuous_iff_continuousAt.mpr fun _ => (A.base_d z _).continuousAt
  change Continuous (fun q : ℝ × ℝ => A.curve z q.1 q.2)
  simp only [formula]
  exact ((v.comp A.time.continuous).comp continuous_fst).add
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0)
      (f:=A.field) A.field_cont)

theorem curve_d (z : ℂ) (t x : ℝ) : HasDerivAt (A.curve z t) (A.field t x) x := by
  rw [show A.curve z t = _ from funext (A.formula z t)]
  exact (intervalIntegral.integral_hasDerivAt_right ((A.vector_cont t).intervalIntegrable _ _)
    (A.vector_cont t).stronglyMeasurable.stronglyMeasurableAtFilter
    (A.vector_cont t).continuousAt).const_add _

theorem slab (z : ℂ) (a b : ℝ) (j : ℕ) : ArcGauge.Slab a b j (A.curve z) :=
  (ArcGauge.slab_succ ((A.curve_cont z).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun t _ => A.curve_d z t) (A.field_slab a b j)).lower (Nat.le_succ _)

theorem field_norm (t x : ℝ) : ‖A.field t x‖ = A.speed t := by
  simp [field,direction,Complex.norm_exp,abs_of_pos (A.pos t)]

theorem nonzero (z : ℂ) (t x : ℝ) : deriv (A.curve z t) x ≠ 0 := by
  rw [(A.curve_d z t x).deriv,← norm_ne_zero_iff,A.field_norm]
  exact (A.pos t).ne'

theorem step_eq (z : ℂ) (i : 0 ≤ t) (x : ℝ) :
    A.curve z t (x+period) = A.curve z t x + (P:ℂ) := by
  have v : Function.Periodic (A.field t) period := fun y => by
    rw [field,field,A.cycle t y]
  have q := A.vector_cont t
  have k := (inverse_after A.valid A.basin i).1
  have u : (∫ y in (0:ℝ)..period, A.field t y) = (P:ℂ) := by
    simp only [field,speed,angle,Complex.real_smul]
    exact (conserved (A.valid (A.time t)) ⟨k,le_rfl⟩).trans A.basin.fixed
  have j := v.intervalIntegral_add_eq x 0
  rw [zero_add,u] at j
  rw [formula,formula,← intervalIntegral.integral_add_adjacent_intervals
    (q.intervalIntegrable 0 x) (q.intervalIntegrable x (x+period)),j,add_assoc]

theorem start {γ : ℝ → ℂ}
    (d : ∀ x, HasDerivAt γ ((A.r:ℂ) * direction (A.θ 0 x)) x) :
    A.curve (γ 0) 0 = γ := by
  have y : A.curve (γ 0) 0 0 = γ 0 := by simp [formula,base,movingBase,time_zero]
  have l (x : ℝ) : HasDerivAt (A.curve (γ 0) 0 - γ) 0 x := by
    have v := A.curve_d (γ 0) 0 x
    rw [field,speed_zero,angle_zero,Complex.real_smul] at v
    simpa only [sub_self] using v.sub (d x)
  funext x
  have m := is_const_of_deriv_eq_zero (fun s => (l s).differentiableAt) (fun s => (l s).deriv) x 0
  simpa only [Pi.sub_apply,y,sub_self,sub_eq_zero] using m

end Run

end

/-! ## Joint smoothness and the physical normal projection -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r h t P D a b x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

namespace Run
variable (A : Run P)

def rate (t x : ℝ) :=
  (A.speed t ^ 4)⁻¹ • (A.speed t • AngleRecovery.velocity (A.angle t) x)

theorem rate_d (z : ℂ) (i : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => A.curve z s x) (A.rate t x) t := by
  have v := position_time ((A.valid (A.time t+1)).native A.r) (A.base z)
    ⟨A.time_pos i,lt_add_one _⟩ (A.base_d z _) x
  apply (v.scomp t (A.time_rate i.le)).congr_deriv
  simp only [rate,speed,angle,Complex.real_smul]

theorem rate_rows (b : ℝ) (j : ℕ) : Rows 0 b j A.rate := by
  obtain ⟨c,w⟩ := A.jet_rows b j
  exact ((w.pow 4).inv (fun t _ _ => pow_ne_zero _ (A.pos t).ne')).smul
    (w.smul (row_velocity c))

theorem curve_rows (z : ℂ) (b : ℝ) (j : ℕ) : Rows 0 b j (A.curve z) := by
  induction j with
  | zero => exact start_rows (fun _ _ _ _ => A.slab ..)
  | succ j ih => exact ih.gain (A.rate_rows b j) fun _ i => A.rate_d z i.1

theorem smooth (z : ℂ) (i : 0 < t) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (A.curve z)) (t,x) :=
  Rows.finish (A.curve_rows z (t+1)) ⟨i,lt_add_one _⟩ x

theorem physical_law (z : ℂ) (i : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => A.curve z s x)
      ((tangentRate (A.angle t) x / A.speed t ^ 3) • Flow.tangent (A.curve z t) x -
        Flow.force (A.curve z t) x • Flow.normal (A.curve z t) x) t := by
  have v := reconstructed_normal_law ((A.valid (A.time t+1)).native A.r) (A.base z)
    ⟨A.time_pos i,lt_add_one _⟩ (A.pos t) (A.base_d z _) x
  apply (v.scomp t (A.time_rate i.le)).congr_deriv
  change (A.speed t ^ 4)⁻¹ • ((A.speed t*tangentRate (A.angle t) x) •
    Flow.tangent (A.curve z t) x - (A.speed t ^ 4*Flow.force (A.curve z t) x) •
      Flow.normal (A.curve z t) x) = _
  rw [smul_sub,smul_smul,smul_smul,inv_mul_cancel_left₀ (pow_ne_zero _ (A.pos t).ne')]
  congr 2
  field_simp [(A.pos t).ne']

open Modulation

theorem free (z : ℂ) (i : 0 < t) (x : ℝ) : normalDefect (A.curve z) t x = 0 := by
  have p := Flow.tangent_unit (A.nonzero z t) x
  have y : inner ℝ (Flow.normal (A.curve z t) x) (Flow.tangent (A.curve z t) x) = 0 := by
    rw [Flow.normal,normal_pair,Complex.conj_mul',p,Complex.ofReal_one,one_pow,Complex.one_im]
  have u : ‖Flow.normal (A.curve z t) x‖ = 1 := by rw [Flow.normal,norm_mul,p,Complex.norm_I,one_mul]
  rw [normalDefect,defect,(A.physical_law z i x).deriv,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,y,real_inner_self_eq_norm_sq,u]
  ring

end Run

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.Run.curve_d
#print axioms MigrationGeometry.Carrier.AffineCell.Run.slab
#print axioms MigrationGeometry.Carrier.AffineCell.Run.nonzero
#print axioms MigrationGeometry.Carrier.AffineCell.Run.step_eq
#print axioms MigrationGeometry.Carrier.AffineCell.Run.start
#print axioms MigrationGeometry.Carrier.AffineCell.Run.rate_d
#print axioms MigrationGeometry.Carrier.AffineCell.Run.smooth
#print axioms MigrationGeometry.Carrier.AffineCell.Run.physical_law
#print axioms MigrationGeometry.Carrier.AffineCell.Run.free

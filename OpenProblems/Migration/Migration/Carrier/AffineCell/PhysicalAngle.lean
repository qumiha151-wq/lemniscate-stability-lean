import Migration.Carrier.AffineCell.EternalAngle
import Migration.Carrier.Smoothing.JointRegularity

/-! # Joint regularity of the affine angle in physical time -/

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

theorem row_jet (d : Rows a b j W) (n : ℕ) :
    Rows a b j (fun t => iteratedDeriv n (W t)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using d
  | succ n ih => simp only [iteratedDeriv_succ]; exact ih.partial

theorem row_neg (d : Rows a b j W) : Rows a b j (fun t x => -W t x) :=
  d.map Neg.neg fun _ _ _ => contDiffAt_id.neg

theorem row_average (d : Rows a b j u) :
    Rows a b j (fun t _ => AngleRecovery.average (u t)) :=
  (d.integral.at_point period).div_const period

theorem row_stress (d : Rows a b j θ) :
    Rows a b j (fun t => AngleRecovery.stress (θ t)) :=
  ((row_jet d 2).pow 2).sub (((row_jet d 1).pow 4).div_const 2)

theorem row_flux (d : Rows a b j θ) :
    Rows a b j (fun t => integralStress (θ t)) :=
  ((row_stress d).sub (row_average (row_stress d))).integral

theorem row_angle (d : Rows a b j θ) :
    Rows a b j (fun t => AngleRecovery.phaseRate (θ t)) :=
  ((row_neg (row_jet d 4)).sub
    (((Rows.const (5/2:ℝ)).mul ((row_jet d 1).pow 2)).mul (row_jet d 2))).add
    ((row_jet d 1).mul ((row_flux d).sub (row_average (row_flux d))))

theorem row_tangent (d : Rows a b j θ) :
    Rows a b j (fun t => tangentRate (θ t)) :=
  ((row_flux d).sub (row_average (row_flux d))).sub ((row_jet d 1).mul (row_jet d 2))

theorem row_normal (d : Rows a b j θ) :
    Rows a b j (fun t => normalRate (θ t)) :=
  row_neg ((row_jet d 3).add (((row_jet d 1).pow 3).div_const 2))

theorem row_direction (d : Rows a b j θ) :
    Rows a b j (fun t x => direction (θ t x)) :=
  d.map direction fun _ _ _ =>
    (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const).cexp

theorem row_velocity (d : Rows a b j θ) :
    Rows a b j (fun t => AngleRecovery.velocity (θ t)) :=
  ((row_tangent d).smul (row_direction d)).add
    ((row_normal d).smul ((row_direction d).map (fun x => Complex.I*x)
      fun _ _ _ => contDiffAt_const.mul contDiffAt_id))

theorem row_const_time {g : ℝ → E} (d : Continuous g) :
    Rows a b 0 (fun t _ => g t) := by
  apply start_rows
  intro c _ _ i
  exact ArcGauge.slab_fixed (d.comp continuous_subtype_val)

end

/-! ## Smooth physical-time angle and radius on the entire positive half-line -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r h t P D a b x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

/-- The radius at launch, a continuous angle lift and its global solution.
The displacement per cell is P, not necessarily the length of the cell. -/
structure Run (P : ℝ) where
  r : ℝ
  θ : ℝ → ℝ → ℝ
  valid : Eternal θ
  basin : Basin P r (θ 0)

theorem Basin.start (w : Basin P r f) (v : Function.Periodic f period) (c : ContDiff ℝ ∞ f) :
    ∃ A : Run P, A.r = r ∧ A.θ 0 = f := by
  obtain ⟨θ,m,e⟩ := w.global v c
  exact ⟨⟨r,θ,m,by rw [e]; exact w⟩,rfl,e⟩

namespace Run
variable (A : Run P)

def time := (physicalTime A.valid A.basin).symm

def speed (t : ℝ) := radiusFromPhase A.r A.θ (A.time t)

def angle (t : ℝ) := A.θ (A.time t)

theorem time_zero : A.time 0 = 0 := inverse_zero A.valid A.basin

theorem time_pos (i : 0 < t) : 0 < A.time t := inverse_pos A.valid A.basin i

theorem time_rate (i : 0 ≤ t) : HasDerivAt A.time (A.speed t ^ 4)⁻¹ t :=
  inverse_rate A.valid A.basin i

theorem pos (t : ℝ) : 0 < A.speed t := metric_positive A.basin.radius A.θ _

theorem speed_zero : A.speed 0 = A.r := by rw [speed,time_zero,metric_launch]

theorem angle_zero : A.angle 0 = A.θ 0 := by rw [angle,time_zero]

theorem cycle (t : ℝ) : Function.Periodic (A.angle t) period := (A.valid 0).periodic _

theorem regular (t : ℝ) : ContDiff ℝ ∞ (A.angle t) := (A.valid 0).smooth _

theorem speed_cont : Continuous A.speed :=
  ((A.valid 0).r_cont A.r).comp A.time.continuous

theorem angle_slab (a b : ℝ) (j : ℕ) : ArcGauge.Slab a b j A.angle := by
  refine ⟨fun t _ => (A.regular t).of_le (WithTop.coe_le_coe.mpr le_top),fun i _ => ?_⟩
  exact ((A.valid 0).joint i).comp
    ((A.time.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

theorem angle_rate (i : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => A.angle s x)
      ((A.speed t ^ 4)⁻¹ * AngleRecovery.phaseRate (A.angle t) x) t := by
  have v := (A.valid (A.time t+1)).rate (A.time t) ⟨A.time_pos i,lt_add_one _⟩ x
  exact v.scomp t (A.time_rate i.le)

theorem speed_rate (i : 0 < t) :
    HasDerivAt A.speed ((A.speed t ^ 4)⁻¹ *
      (-A.speed t * AngleRecovery.average (AngleRecovery.stress (A.angle t)))) t :=
  ((A.valid 0).r_rate A.r _).scomp t (A.time_rate i.le)

theorem jet_rows (b : ℝ) (j : ℕ) :
    Rows 0 b j A.angle ∧ Rows 0 b j (fun t _ => A.speed t) := by
  induction j with
  | zero =>
    exact ⟨start_rows (fun _ _ _ _ => A.angle_slab ..),row_const_time A.speed_cont⟩
  | succ j ih =>
    obtain ⟨v,w⟩ := ih
    have f := (w.pow 4).inv (fun t _ _ => pow_ne_zero _ (A.pos t).ne')
    exact ⟨v.gain (f.mul (row_angle v)) (fun _ k => A.angle_rate k.1),
      w.gain (f.mul ((row_neg w).mul (row_average (row_stress v))))
        (fun _ k _ => A.speed_rate k.1)⟩

theorem angle_smooth (i : 0 < t) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry A.angle) (t,x) :=
  Rows.finish (fun j => (A.jet_rows (t+1) j).1) ⟨i,lt_add_one _⟩ x

theorem speed_smooth (i : 0 < t) : ContDiffAt ℝ ∞ A.speed t :=
  (Rows.finish (fun j => (A.jet_rows (t+1) j).2) ⟨i,lt_add_one _⟩ 0).comp t
    (f:=fun x => (x,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)

end Run

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.row_angle
#print axioms MigrationGeometry.Carrier.AffineCell.row_velocity
#print axioms MigrationGeometry.Carrier.AffineCell.Basin.start
#print axioms MigrationGeometry.Carrier.AffineCell.Run.jet_rows
#print axioms MigrationGeometry.Carrier.AffineCell.Run.angle_smooth
#print axioms MigrationGeometry.Carrier.AffineCell.Run.speed_smooth

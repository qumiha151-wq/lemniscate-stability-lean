import Migration.Carrier.AffineCell.PlaneMotion
import Migration.Carrier.ArcGauge.MovingLabels
import Migration.Carrier.TraceInvariants

/-! # Smooth arclength maps and angle lifts for an affine track -/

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

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation

/-- The ordered normalized arclength, anchored at zero. -/
def radius (A : Slice) := A.len / period
def toArc (A : Slice) (x : ℝ) := prim A.σ x / radius A

variable (A)

theorem radius_pos : 0 < radius A := div_pos A.len_pos PhysicalModes.period_pos

theorem len_eq : prim A.σ period = A.len := by
  simp only [Slice.len,Slice.total,moment,mul_one]

theorem toArc_d (x : ℝ) : HasDerivAt (toArc A) (A.σ x / radius A) x :=
  (prim_d A.cs x).div_const _

theorem toArc_mono : StrictMono (toArc A) :=
  strictMono_of_deriv_pos fun x =>
    (div_pos (A.reg x) (radius_pos A)).trans_eq (toArc_d A x).deriv.symm

theorem toArc_zero : toArc A 0 = 0 := by simp [toArc,prim]

theorem toArc_step (x : ℝ) : toArc A (x+period) = toArc A x + period := by
  have q : Function.Periodic A.σ period := A.ps
  have d : prim A.σ (x+period) = prim A.σ x + prim A.σ period := by
    unfold prim
    rw [← intervalIntegral.integral_add_adjacent_intervals (A.cs.intervalIntegrable 0 x)
      (A.cs.intervalIntegrable x (x+period)),q.intervalIntegral_add_eq _ 0,zero_add]
  rw [toArc,toArc,d,add_div,len_eq,radius,div_div_eq_mul_div,div_div_eq_mul_div,
    mul_div_cancel_left₀ _ A.len_pos.ne']

def change : ℝ ≃o ℝ :=
  (toArc_mono A).orderIsoOfSurjective _ (ArcGauge.onto_lift
    (continuous_iff_continuousAt.mpr fun x => (toArc_d A x).continuousAt) (toArc_step A))

theorem change_zero : change A 0 = 0 := toArc_zero A

theorem back_zero : (change A).symm 0 = 0 :=
  (change A).symm_apply_eq.mpr (change_zero A).symm

theorem back_step (x : ℝ) : (change A).symm (x+period) = (change A).symm x + period := by
  apply (change A).injective
  rw [OrderIso.apply_symm_apply,show change A _ = _ from toArc_step A ((change A).symm x)]
  rw [show toArc A _ = x from (change A).apply_symm_apply x]

theorem back_d (x : ℝ) :
    HasDerivAt (change A).symm (radius A / A.σ ((change A).symm x)) x := by
  rw [← inv_div]
  exact HasDerivAt.of_local_left_inverse (change A).symm.continuous.continuousAt
    (toArc_d A _) (div_pos (A.reg _) (radius_pos A)).ne'
    (Eventually.of_forall fun _ => (change A).apply_symm_apply _)

theorem back_smooth (s : ContDiff ℝ ∞ A.σ) : ContDiff ℝ ∞ (change A).symm := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using (change A).symm.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (back_d A x).differentiableAt,by simp,?_⟩
    rw [show deriv (change A).symm = _ from funext fun x => (back_d A x).deriv]
    exact contDiff_const.div ((s.of_le (WithTop.coe_le_coe.mpr le_top)).comp ih)
      (fun _ => (A.reg _).ne')

end

/-! ## The geometric angle lift of a smooth tracked cell is smooth -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation

def Draws (A : Slice) (P : ℝ) (γ : ℝ → ℂ) :=
  A.Track P (fun x => (γ x).re) (fun x => (γ x).im)

variable (h : Draws A P γ)
include h

theorem Draws.vector (x : ℝ) :
    HasDerivAt γ (A.σ x • direction (A.θ x)) x := by
  have v := ((Slice.Track.dx h x).ofReal_comp.add
    ((Slice.Track.dy h x).ofReal_comp.mul_const Complex.I))
  rw [show (fun y => ((γ y).re:ℂ)) + (fun y => ((γ y).im:ℂ)*Complex.I) = γ from
    funext fun y => Complex.re_add_im (γ y)] at v
  apply v.congr_deriv
  apply Complex.ext <;> simp [Complex.real_smul,direction,Complex.exp_re,Complex.exp_im, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem Draws.nonzero (x : ℝ) : deriv γ x ≠ 0 := by
  rw [(h.vector x).deriv]
  exact smul_ne_zero (A.reg x).ne' (Complex.exp_ne_zero _)

theorem Draws.speed : Flow.speed γ = A.σ := by
  funext x
  rw [Flow.speed,(h.vector x).deriv]
  simp [direction,Complex.norm_exp,abs_of_pos (A.reg x)]

theorem Draws.tangent : Flow.tangent γ = fun x => direction (A.θ x) := by
  funext x
  rw [Flow.tangent,Flow.arcDerivative,h.speed,(h.vector x).deriv,inv_smul_smul₀ (A.reg x).ne']

theorem Draws.smooth_speed (k : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ A.σ := by
  rw [← h.speed]
  exact (smooth_deriv k).norm ℂ h.nonzero

theorem Draws.smooth_angle (k : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ A.θ := by
  have v : ContDiff ℝ ∞ (fun x => direction (A.θ x)) := by
    rw [← h.tangent]
    rw [show Flow.tangent γ = A.σ⁻¹ • deriv γ from funext fun x => by
      rw [Flow.tangent,Flow.arcDerivative,h.speed]; rfl]
    exact ((h.smooth_speed k).inv fun x => (A.reg x).ne').smul (smooth_deriv k)
  have e : deriv A.θ = fun x => (deriv (fun y => direction (A.θ y)) x *
      conj (direction (A.θ x))).im := by
    funext x
    have u : ‖direction (A.θ x)‖ = 1 := by simp [direction,Complex.norm_exp]
    rw [(A.dt x).deriv,(direction_rate (A.dt x)).deriv,mul_assoc,Complex.mul_conj',u]
    simp
  rw [contDiff_infty_iff_deriv,e]
  exact ⟨fun x => (A.dt x).differentiableAt,
    Complex.imCLM.contDiff.comp ((smooth_deriv v).mul (Complex.conjCLE.contDiff.comp v))⟩

theorem Draws.smooth_change (k : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (change A) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (toArc_d A x).differentiableAt,?_⟩
  rw [show deriv (change A) = fun x => A.σ x / radius A from funext fun x => (toArc_d A x).deriv]
  exact (h.smooth_speed k).div_const _

theorem Draws.period (x : ℝ) : γ (x+period) = γ x + (P:ℂ) := by
  apply Complex.ext
  · simpa only [Complex.add_re,Complex.ofReal_re] using Slice.Track.shift h x
  simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using Slice.Track.per h x

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.toArc_step
#print axioms MigrationGeometry.Carrier.AffineCell.back_d
#print axioms MigrationGeometry.Carrier.AffineCell.back_smooth
#print axioms MigrationGeometry.Carrier.AffineCell.Draws.vector
#print axioms MigrationGeometry.Carrier.AffineCell.Draws.smooth_angle
#print axioms MigrationGeometry.Carrier.AffineCell.Draws.smooth_change

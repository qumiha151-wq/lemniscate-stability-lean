import Migration.Carrier.OppositeHeat.AngularRegularity

/-! # Turn traces and a period average close the equations in the metric angle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace OppositeHeat

section
open Smoothing ChartRegularity MaterialPhase MaterialPhase.Chart
variable {a b t x q : ℝ} {j : ℕ} {Φ : Correction.Fields}
variable {X V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}

def angularPoint (Φ : Correction.Fields) := pull Φ (pos Φ)
def angularTangent (Φ : Correction.Fields) (t x : ℝ) :=
  angularStress Φ t x / (factor Φ t:ℂ)
def angularVelocity (Φ : Correction.Fields) (t x : ℝ) :=
  (angularSpeed Φ t x:ℂ) * angularTangent Φ t x - (dilation Φ t:ℂ) * angularPoint Φ t x -
    (factor Φ t:ℂ) * (ratio Φ t x * angularStress Φ t x)

variable (h : Seed Φ)
include h

theorem field_t :
    DT (angularStress Φ) (fun t x => ratioFlux Φ t x * angularStress Φ t x) := by
  have s := h.dt_pull h.stress_first.time h.stress_dx h.stress_first.ct
    (h.slope_first.cont.mul h.stress_first.cont)
  intro t b x
  apply (s t b x).congr_deriv
  dsimp only [ratioFlux,angularStress,pull]
  rw [h.stress_t_eq b,Complex.real_smul,sub_mul,mul_assoc]

theorem point_dx :
    DX Φ (pos Φ) (fun t q => Chart.stress Φ t q / (factor Φ t:ℂ)) := by
  intro t b q
  apply (h.pos_first.space t b q).congr_deriv
  dsimp only
  rw [Complex.real_smul,Chart.stress,←mul_div_assoc,←mul_assoc,←Complex.ofReal_mul,
    mul_comm (gridQ Φ t q),h.grid_scale b]
  exact (mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (h.factor_pos b).ne')).symm

theorem point_x : DQ (angularPoint Φ) (angularTangent Φ) := h.dx_pull (point_dx h)

theorem point_t : DT (angularPoint Φ) (angularVelocity Φ) := by
  have s := h.dt_pull h.pos_time (point_dx h) h.pos_first.ct
    (h.stress_first.cont.div h.cFactor.cast
      (fun _ b _ => Complex.ofReal_ne_zero.mpr (h.factor_pos b).ne'))
  intro t b x
  apply (s t b x).congr_deriv
  let q := backQ Φ t x
  have r := h.position_law b q
  have e := (h.grid_scale b q)
  have c : (factor Φ t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (h.factor_pos b).ne'
  dsimp only [angularVelocity,angularPoint,angularTangent,angularStress,angularSpeed,ratio,pull,
    speed,advection]
  rw [←r,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul]
  have y : (gridQ Φ t q:ℂ)*Chart.stress Φ t q = (factor Φ t:ℂ)*tangent Φ t q := by
    rw [Chart.stress,←mul_assoc,←Complex.ofReal_mul,mul_comm (gridQ Φ t q),e]
  field_simp
  linear_combination -(β Φ t q:ℂ) * y

end

/-! ## The horizontal stress has a simple zero at every turn -/

section
open Smoothing ChartRegularity MaterialPhase MaterialPhase.Chart
variable {a b t x q : ℝ} {j : ℕ} {Φ : Correction.Fields}
variable {X V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}

def fieldSlope (Φ : Correction.Fields) (t x : ℝ) := ratio Φ t x * angularStress Φ t x

def restingRate (Φ : Correction.Fields) (t x : ℝ) :=
  (factor Φ t:ℂ)^2 * conj (ratioX Φ t x) +
    ((dilation Φ t:ℂ) + (factor Φ t:ℂ)^2 * conj (ratio Φ t x ^ 2))

variable (h : Seed Φ)
include h

theorem origin (z : t<0) : backQ Φ t 0 = 0 := by
  simpa [grid,primitive] using h.left z 0

theorem real_anchor (z : t<0) : (angularStress Φ t 0).re = 0 := by
  simp [angularStress,pull,origin h z,Chart.stress,tangent]

theorem slope_nonzero (z : t<0) (s : sin q=0) :
    (fieldSlope Φ t (grid Φ t q)).re ≠ 0 := by
  have e := congrArg Complex.re (h.stress_q_eq z q)
  simp only [stressQ,tangent,second,Complex.add_re,Complex.re_ofReal_mul,Complex.neg_re,
    Complex.ofReal_re,Complex.I_re,s,mul_zero,neg_zero,add_zero,zero_add] at e
  have k := sin_sq_add_cos_sq q
  rw [s,zero_pow (by decide : (2:ℕ)≠0),zero_add] at k
  have c : cos q ≠ 0 := by intro u; simp [u] at k
  intro y
  simp only [fieldSlope,ratio,angularStress,pull,h.left z q] at y
  rw [y,mul_zero] at e
  exact mul_ne_zero (h.nonzero _ z q) (neg_ne_zero.mpr c) e

theorem slope_origin (z : t<0) : (fieldSlope Φ t 0).re ≠ 0 := by
  simpa [grid,primitive] using slope_nonzero h z sin_zero

theorem scale_origin (z : t<0) :
    dilation Φ t = -(factor Φ t * (fieldSlope Φ t 0).re) := by
  have d := congrArg Complex.re (h.position_law z 0)
  simp [tangent,velocity,pos,SlowHeat.oval] at d
  simp only [fieldSlope,ratio,angularStress,pull,origin h z,Complex.mul_re]
  exact neg_eq_iff_eq_neg.mp d

end

/-! ## Pin down the integration constant from the fixed turn -/

section
open Smoothing ChartRegularity MaterialPhase MaterialPhase.Chart
variable {a b t x q : ℝ} {j : ℕ} {Φ : Correction.Fields}
variable {X V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}

variable (h : Seed Φ)
include h

theorem anchored_rate (z : t<0) :
    (ratioFlux Φ t 0 * angularStress Φ t 0).re = 0 := by
  have y := ChartRecovery.real_derivative (field_t h t z 0)
  have e : HasDerivAt (fun _ : ℝ => (0:ℝ))
      (ratioFlux Φ t 0 * angularStress Φ t 0).re t :=
    y.congr_of_eventuallyEq ((gt_mem_nhds z).mono fun s p => (real_anchor h p).symm)
  exact e.unique (hasDerivAt_const t 0)

theorem flux_split (z : t<0) (x : ℝ) :
    ratioFlux Φ t x = restingRate Φ t x + (angularSpeed Φ t x:ℂ) * ratio Φ t x := by
  rw [h.flux_formula z,restingRate,lowerFlux,←add_assoc]

theorem speed_origin (z : t<0) :
    angularSpeed Φ t 0 =
      - (restingRate Φ t 0 * angularStress Φ t 0).re / (fieldSlope Φ t 0).re := by
  apply (eq_div_iff (slope_origin h z)).mpr
  have k := anchored_rate h z
  rw [flux_split h z,add_mul,mul_assoc,Complex.add_re,Complex.re_ofReal_mul] at k
  exact eq_neg_of_add_eq_zero_right k

end

/-! ## The mean of the drift law determines the time derivative of the scale -/

section
open Smoothing ChartRegularity MaterialPhase MaterialPhase.Chart
variable {a b t x q : ℝ} {j : ℕ} {Φ : Correction.Fields}
variable {X V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}

def production (Φ : Correction.Fields) (t x : ℝ) :=
  2*dilation Φ t + 2*factor Φ t^2*(ratio Φ t x ^ 2).re

variable (h : Seed Φ)
include h

theorem production_cont : OnPast (production Φ) :=
  ((OnPast.const 2).mul h.dilation_cont).add
    (((OnPast.const 2).mul (h.cFactor.pow 2)).mul (h.ratio_first.cont.pow 2).re)

theorem rest_formula (p : t<0) (x : ℝ) :
    speedRest Φ t x - speedRest Φ t 0 =
      primitive (production Φ) t x - x * (factorT Φ t / factor Φ t) := by
  have f := (production_cont h).slice p
  have e : speedSource Φ t = fun x => production Φ t x - factorT Φ t / factor Φ t := by
    funext x
    rw [speedSource,production]
    ring
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x)
    (f:=speedRest Φ t) (f':=speedSource Φ t) (fun y _ => h.speed_equation t p y)
    (by rw [e]; exact (f.sub continuous_const).intervalIntegrable _ _)
  rw [←d,e,intervalIntegral.integral_sub (f.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rfl

theorem rate_average (p : t<0) :
    factorT Φ t / factor Φ t = primitive (production Φ) t (2*π) / (2*π) := by
  have r := rest_formula h p (2*π)
  have k : speedRest Φ t (2*π) = speedRest Φ t 0 := by
    have v := h.angular_period p 0
    have u := h.ratio_period p 0
    rw [zero_add] at v u
    rw [speedRest,speedRest,u,v]
  rw [k,sub_self,eq_comm,sub_eq_zero] at r
  rw [r,mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π≠0)]

end

end OppositeHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.OppositeHeat.field_t
#print axioms MigrationGeometry.Carrier.OppositeHeat.point_dx
#print axioms MigrationGeometry.Carrier.OppositeHeat.point_x
#print axioms MigrationGeometry.Carrier.OppositeHeat.point_t
#print axioms MigrationGeometry.Carrier.OppositeHeat.origin
#print axioms MigrationGeometry.Carrier.OppositeHeat.real_anchor
#print axioms MigrationGeometry.Carrier.OppositeHeat.slope_nonzero
#print axioms MigrationGeometry.Carrier.OppositeHeat.slope_origin
#print axioms MigrationGeometry.Carrier.OppositeHeat.scale_origin
#print axioms MigrationGeometry.Carrier.OppositeHeat.anchored_rate
#print axioms MigrationGeometry.Carrier.OppositeHeat.flux_split
#print axioms MigrationGeometry.Carrier.OppositeHeat.speed_origin
#print axioms MigrationGeometry.Carrier.OppositeHeat.production_cont
#print axioms MigrationGeometry.Carrier.OppositeHeat.rest_formula
#print axioms MigrationGeometry.Carrier.OppositeHeat.rate_average

import LengthGrowth.TwoEnds.SignedClosure

/-! # Geometric meaning of the endpoint projections for either sign of arclength -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open Frame.Turning

variable {α x₀ y₀ : ℝ}

def angle (k : ℝ → ℝ) (α s : ℝ) := α + bend s k

def point (k : ℝ → ℝ) (α x₀ y₀ s : ℝ) :=
  (x₀ + ∫ x in (0:ℝ)..s, cos (angle k α x),
   y₀ + ∫ x in (0:ℝ)..s, sin (angle k α x))

theorem angle_deriv (c : Continuous k) (α s : ℝ) :
    HasDerivAt (angle k α) (k s) s :=
  (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 s)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add α

theorem angle_cont (c : Continuous k) (α : ℝ) : Continuous (angle k α) :=
  continuous_iff_continuousAt.mpr fun s => (angle_deriv c α s).continuousAt

theorem point_deriv (c : Continuous k) (α x₀ y₀ s : ℝ) :
    HasDerivAt (fun x => (point k α x₀ y₀ x).1) (cos (angle k α s)) s ∧
    HasDerivAt (fun x => (point k α x₀ y₀ x).2) (sin (angle k α s)) s := by
  have i := continuous_cos.comp (angle_cont c α)
  have j := continuous_sin.comp (angle_cont c α)
  exact ⟨(intervalIntegral.integral_hasDerivAt_right (i.intervalIntegrable 0 s)
    (i.stronglyMeasurableAtFilter _ _) i.continuousAt).const_add x₀,
    (intervalIntegral.integral_hasDerivAt_right (j.intervalIntegrable 0 s)
    (j.stronglyMeasurableAtFilter _ _) j.continuousAt).const_add y₀⟩

def along (k : ℝ → ℝ) (α x₀ y₀ s : ℝ) :=
  dot (angle k α s) (point k α x₀ y₀ s).1 (point k α x₀ y₀ s).2

theorem angle_gap (c : Continuous k) (α s t : ℝ) :
    angle k α s - angle k α t = phase s k t := by
  rw [angle,angle,add_sub_add_left_eq_sub,bend,bend,phase,
    intervalIntegral.integral_interval_sub_left (c.intervalIntegrable 0 s)
      (c.intervalIntegrable 0 t)]

theorem along_eq (c : Continuous k) (α x₀ y₀ s : ℝ) :
    along k α x₀ y₀ s = dot (angle k α s) x₀ y₀ + position s k := by
  let θ := angle k α
  have a : Continuous (fun x => cos (θ x)) := continuous_cos.comp (angle_cont c α)
  have b : Continuous (fun x => sin (θ x)) := continuous_sin.comp (angle_cont c α)
  have r (x) : cos (phase s k x) = cos (θ x)*cos (θ s) + sin (θ x)*sin (θ s) := by
    rw [← angle_gap c α,cos_sub]
    unfold θ
    ring
  unfold along point dot position
  simp only [r]
  rw [intervalIntegral.integral_add (f:=fun x => cos (θ x)*cos (θ s))
    (g:=fun x => sin (θ x)*sin (θ s))
    ((a.mul continuous_const).intervalIntegrable _ _)
    ((b.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  unfold θ
  ring

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.angle_deriv
#print axioms LengthGrowth.TwoEnds.point_deriv
#print axioms LengthGrowth.TwoEnds.along_eq

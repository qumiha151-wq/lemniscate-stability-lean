import BernoulliFlow.Transport

/-! # Curvature and force in arclength units -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

namespace BernoulliFlow


namespace Evolution

open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning OneTurnFlow
open Contraction Entry

open Smoothing (slice slice_eq)
variable (c : ForwardImmersion) {t : ℝ}

def κ (t x : ℝ) := rad c t*curvature (X c t) (point c t x)
def κ₁ (t x : ℝ) := rad c t^2*curvatureGradient (X c t) (point c t x)
def κ₂ (t x : ℝ) := rad c t^3*curvatureSecond (X c t) (point c t x)
def forceN (t x : ℝ) := rad c t^3*ActualFlow.force (X c t) (point c t x)
def forceN₁ (t x : ℝ) := rad c t^4*arcDerivative (X c t) (ActualFlow.force (X c t)) (point c t x)
def forceN₂ (t x : ℝ) :=
  rad c t^5*arcDerivative (X c t) (arcDerivative (X c t) (ActualFlow.force (X c t))) (point c t x)

theorem reg (t : ℝ) (u : ℝ) : deriv (X c t) u ≠ 0 := (slice c t).regular u
theorem smooth (t : ℝ) : ContDiff ℝ ∞ (X c t) := (slice c t).smooth
theorem periodic (t : ℝ) : Function.Periodic (X c t) c.period := (slice c t).periodic

theorem pull_d (t : ℝ) {f : ℝ → ℝ} (h : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (fun z => f (point c t z))
      (rad c t*arcDerivative (X c t) f (point c t x)) x := by
  apply ((h _).hasDerivAt.comp x (point_d c t x)).congr_deriv
  rw [arcDerivative,smul_eq_mul];ring

theorem unit_d (t x : ℝ) (n : ℕ) {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    HasDerivAt (fun z => rad c t^n*f (point c t z))
      (rad c t^(n+1)*arcDerivative (X c t) f (point c t x)) x := by
  apply ((pull_d c t (h.differentiable (by simp)) x).const_mul _).congr_deriv
  rw [pow_succ];ring

theorem κ_d (t x : ℝ) : HasDerivAt (κ c t) (κ₁ c t x) x := by
  have a := unit_d c t x 1 (curvature_smooth (smooth c t) (reg c t))
  rw [pow_one] at a
  exact a

theorem κ₁_d (t x : ℝ) : HasDerivAt (κ₁ c t) (κ₂ c t x) x :=
  unit_d c t x 2 (curvatureGradient_smooth (smooth c t) (reg c t))

theorem forceN_d (t x : ℝ) : HasDerivAt (forceN c t) (forceN₁ c t x) x :=
  unit_d c t x 3 (force_smooth (smooth c t) (reg c t))

theorem forceN₁_d (t x : ℝ) : HasDerivAt (forceN₁ c t) (forceN₂ c t x) x :=
  unit_d c t x 4 (arcDerivative_smooth (smooth c t) (reg c t)
    (force_smooth (smooth c t) (reg c t)))

theorem force_id (t x : ℝ) : forceN c t x=κ₂ c t x+κ c t x^3/2 := by
  unfold forceN κ₂ κ ActualFlow.force;ring

theorem κ_p (t : ℝ) : Function.Periodic (κ c t) tau := by
  intro x;unfold κ;rw [point_period,curvature_periodic (smooth c t) (reg c t) (periodic c t)]

theorem forceN_p (t : ℝ) : Function.Periodic (forceN c t) tau := by
  intro x;unfold forceN;rw [point_period,force_periodic (smooth c t) (reg c t) (periodic c t)]

@[fun_prop] theorem κ_c (t : ℝ) : Continuous (κ c t) := cont (κ_d c t)
@[fun_prop] theorem κ₁_c (t : ℝ) : Continuous (κ₁ c t) := cont (κ₁_d c t)
@[fun_prop] theorem forceN_c (t : ℝ) : Continuous (forceN c t) := cont (forceN_d c t)
@[fun_prop] theorem forceN₁_c (t : ℝ) : Continuous (forceN₁ c t) := cont (forceN₁_d c t)

@[fun_prop] theorem κ₂_c (t : ℝ) : Continuous (κ₂ c t) := by
  rw [show κ₂ c t=(fun x => forceN c t x-κ c t x^3/2) by funext x;rw [force_id];ring]
  fun_prop

theorem fields (t : ℝ) : Jet (κ c t) (κ₁ c t) (κ₂ c t) :=
  ⟨κ_p c t,κ_d c t,κ₁_d c t,κ₂_c c t⟩
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.fields
#print axioms BernoulliFlow.Evolution.forceN₁_d
#print axioms BernoulliFlow.Evolution.force_id

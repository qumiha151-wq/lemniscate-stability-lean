import PenalizedMigration.EnergyBarrier

/-! Derivation of the nonlocal tangential velocity, length and centre
from the kinematics of uniform arclength. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

namespace Slice

variable (X : Slice)

def F (w : ℝ → ℝ) (x : ℝ) := - w x - (X.u x)^3/2 + X.M * X.u x

theorem cF {w : ℝ → ℝ} (hw : Continuous w) : Continuous (X.F w) :=
  (hw.neg.sub ((X.cu.pow 3).div_const 2)).add (continuous_const.mul X.cu)

theorem dcum (x : ℝ) : HasDerivAt X.cum (X.v x ^ 2 + X.pot x) x := by
  have aux : ∀ f : ℝ → ℝ, Continuous f → HasDerivAt (prim f) (f x) x := by
    intro f hf
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact (aux (fun t => X.v t ^ 2) (X.cv.pow 2)).add (aux X.pot X.cpot)

/-- The scalar b is the logarithmic length rate. The value of a at label
zero fixes the additive freedom in the tangential speed. -/
structure Gauge (X : Slice) where
  w : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ
  cw : Continuous w
  dv : ∀ x, HasDerivAt X.v (w x) x
  da : ∀ x, HasDerivAt a (X.u x * X.F w x + b) x
  anchor : a 0 = -(X.u 0 * X.v 0)
  pa : a 1 = a 0
  pu : X.u 1 = X.u 0
  pv : X.v 1 = X.v 0
  ps : sin (X.q 1) = sin (X.q 0)
  pc : cos (X.q 1) = cos (X.q 0)

namespace Gauge

variable {X} (H : Gauge X)

theorem transport (x : ℝ) : H.a x + X.u x * X.v x = X.cum x + x * H.b := by
  let f := fun z => H.a z + X.u z * X.v z - (X.cum z + z * H.b)
  have h : ∀ z, HasDerivAt f 0 z := by
    intro z
    apply (((H.da z).add ((X.du z).mul (H.dv z))).sub
      ((X.dcum z).add ((hasDerivAt_id' z).mul_const H.b))).congr_deriv
    unfold F pot
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := f) (f' := fun _ => (0:ℝ)) (fun z _ => h z) (continuous_const.intervalIntegrable ..)
  have h0 : f 0 = 0 := by simp [f,H.anchor,cum,prim]
  rw [h0,sub_zero] at hi
  have he : f x = 0 := by rw [← hi]; simp
  exact sub_eq_zero.mp he

include H in
theorem log_rate : H.b = -X.cum 1 := by
  have h := H.transport 1
  rw [H.pa,H.pu,H.pv,H.anchor] at h
  linarith

theorem tangent (x : ℝ) : H.a x = -(X.u x * X.v x) + X.P x := by
  have h := H.transport x
  rw [H.log_rate] at h
  unfold P
  linarith

def flux (x : ℝ) :=
  X.L * (-(X.v x * cos (X.q x)) + (X.M - X.u x^2)*sin (X.q x))

def vertical (x : ℝ) := X.L * (X.F H.w x * cos (X.q x) + H.a x * sin (X.q x))

theorem cvertical : Continuous H.vertical := by
  have ca : Continuous H.a := continuous_iff_continuousAt.mpr fun x => (H.da x).continuousAt
  exact continuous_const.mul (((X.cF H.cw).mul (continuous_cos.comp X.cq)).add
    (ca.mul (continuous_sin.comp X.cq)))

theorem dflux (x : ℝ) : HasDerivAt (flux (X := X)) (H.vertical x - X.density x) x := by
  apply ((((H.dv x).mul (X.dq x).cos).neg.add
    ((((X.du x).pow 2).const_sub X.M).mul (X.dq x).sin)).const_mul X.L).congr_deriv
  unfold vertical density F
  rw [H.tangent]
  norm_num
  ring

theorem centroid_velocity : av H.vertical = X.drift := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := flux (X := X)) (f' := fun x => H.vertical x - X.density x)
    (fun x _ => H.dflux x) ((H.cvertical.sub X.cdensity).intervalIntegrable ..)
  have hp : flux (X := X) 1 = flux (X := X) 0 := by
    unfold flux
    rw [H.pv,H.pu,H.ps,H.pc]
  change av (fun x => H.vertical x - X.density x) = _ at h
  rw [av_sub H.cvertical X.cdensity,hp,sub_self] at h
  exact sub_eq_zero.mp h

theorem angle_velocity {w' fx x : ℝ} (hw : HasDerivAt H.w w' x)
    (hf : HasDerivAt (X.F H.w) fx x) :
    fx + X.u x * H.a x = X.N x - w' := by
  have h := hf.unique ((hw.neg.sub (((X.du x).pow 3).div_const 2)).add
    ((X.du x).const_mul X.M))
  rw [h,H.tangent]
  unfold N coeff
  norm_num
  ring

end Gauge
end Slice

end PenalizedMigration.AngleEnergy

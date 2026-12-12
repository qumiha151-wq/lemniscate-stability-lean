import LengthGrowth.ActualFlow.RotatingFrame

/-! Geometric compatibility in the fixed coordinate z = s / L.
The tangent angle is anchored at z = 1 and the position at z = 0.
The scalar A is the full tangential drift, including the velocity
of the coordinate system. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

structure MovingFrame where
  L : ℝ
  Ldot : ℝ
  w : ℝ → ℝ
  p : ℝ → ℝ
  F : ℝ → ℝ
  dF : ℝ → ℝ
  ddF : ℝ → ℝ
  A : ℝ → ℝ
  dw : ∀ z ∈ Icc 0 4, HasDerivAt w (L*p z) z
  force : ∀ z ∈ Icc 0 4, HasDerivAt F (L*dF z) z
  slope : ∀ z ∈ Icc 0 4, HasDerivAt dF (L*ddF z) z
  drift : ∀ z ∈ Icc 0 4, HasDerivAt A (L*(1/2-w z*F z)+Ldot) z

namespace MovingFrame

variable (a : MovingFrame) {θ X Y : ℝ → ℝ} {z : ℝ}

def Wdot (z : ℝ) := -a.ddF z - a.w z^2*a.F z + a.A z*a.p z + a.w z/2
def angleRate (z : ℝ) := -a.dF z + a.w z*a.A z
def rateX (θ X : ℝ → ℝ) (z : ℝ) :=
  a.F z*Real.sin (θ z) + a.A z*Real.cos (θ z) - X z/2
def rateY (θ Y : ℝ → ℝ) (z : ℝ) :=
  -a.F z*Real.cos (θ z) + a.A z*Real.sin (θ z) - Y z/2

theorem angle_deriv (hz : z ∈ Icc 0 4) :
    HasDerivAt a.angleRate (a.Ldot*a.w z + a.L*a.Wdot z) z := by
  apply ((a.slope z hz).neg.add ((a.dw z hz).mul (a.drift z hz))).congr_deriv
  unfold Wdot
  ring

theorem angle_one (hA : a.A 1 = 0) (hF : a.dF 1 = 0) : a.angleRate 1 = 0 := by
  simp [angleRate,hA,hF]

theorem angle_integral (hA : a.A 1 = 0) (hF : a.dF 1 = 0)
    (hw : ContinuousOn a.Wdot (Icc 0 4)) (hz : z ∈ Icc 0 4) :
    a.angleRate z = ∫ r in (1:ℝ)..z, a.Ldot*a.w r + a.L*a.Wdot r := by
  have hs : uIcc 1 z ⊆ Icc 0 (4:ℝ) :=
    Icc_subset_Icc (le_min zero_le_one hz.1) (max_le (by norm_num) hz.2)
  have hc : ContinuousOn a.w (Icc 0 4) :=
    fun r hr => (a.dw r hr).continuousAt.continuousWithinAt
  have hi : ContinuousOn (fun r => a.Ldot*a.w r + a.L*a.Wdot r) (uIcc 1 z) :=
    ((continuousOn_const.mul hc).add (continuousOn_const.mul hw)).mono hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hr => a.angle_deriv (hs hr))
    (hi.intervalIntegrable),a.angle_one hA hF,sub_zero]

theorem rateX_deriv (hz : z ∈ Icc 0 4) (hθ : HasDerivAt θ (a.L*a.w z) z)
    (hX : HasDerivAt X (a.L*Real.cos (θ z)) z) :
    HasDerivAt (a.rateX θ X)
      (a.Ldot*Real.cos (θ z) - a.L*a.angleRate z*Real.sin (θ z)) z := by
  apply ((((a.force z hz).mul hθ.sin).add
    ((a.drift z hz).mul hθ.cos)).sub (hX.div_const 2)).congr_deriv
  unfold angleRate
  ring

theorem rateY_deriv (hz : z ∈ Icc 0 4) (hθ : HasDerivAt θ (a.L*a.w z) z)
    (hY : HasDerivAt Y (a.L*Real.sin (θ z)) z) :
    HasDerivAt (a.rateY θ Y)
      (a.Ldot*Real.sin (θ z) + a.L*a.angleRate z*Real.cos (θ z)) z := by
  apply ((((a.force z hz).neg.mul hθ.cos).add
    ((a.drift z hz).mul hθ.sin)).sub (hY.div_const 2)).congr_deriv
  simp only [Pi.neg_apply,angleRate]
  ring

theorem rate_integral (hA : a.A 0 = 0) (hF : a.F 0 = 0) (hX : X 0 = 0) (hY : Y 0 = 0)
    (dθ : ∀ s ∈ Icc 0 4, HasDerivAt θ (a.L*a.w s) s)
    (dX : ∀ s ∈ Icc 0 4, HasDerivAt X (a.L*Real.cos (θ s)) s)
    (dY : ∀ s ∈ Icc 0 4, HasDerivAt Y (a.L*Real.sin (θ s)) s)
    (hz : z ∈ Icc 0 4) :
    a.rateX θ X z = (∫ s in (0:ℝ)..z,
      a.Ldot*Real.cos (θ s) - a.L*a.angleRate s*Real.sin (θ s)) ∧
    a.rateY θ Y z = (∫ s in (0:ℝ)..z,
      a.Ldot*Real.sin (θ s) + a.L*a.angleRate s*Real.cos (θ s)) := by
  have hs : uIcc 0 z ⊆ Icc 0 (4:ℝ) := by
    rw [uIcc_of_le hz.1]
    exact Icc_subset_Icc_right hz.2
  have cθ : ContinuousOn θ (uIcc 0 z) :=
    fun r hr => (dθ r (hs hr)).continuousAt.continuousWithinAt
  have ca : ContinuousOn a.angleRate (uIcc 0 z) :=
    fun _ hr => (a.angle_deriv (hs hr)).continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun s => Real.sin (θ s)) (uIcc 0 z) :=
    Real.continuous_sin.comp_continuousOn cθ
  have cc : ContinuousOn (fun s => Real.cos (θ s)) (uIcc 0 z) :=
    Real.continuous_cos.comp_continuousOn cθ
  have cx : ContinuousOn (fun s => a.Ldot*Real.cos (θ s) -
      a.L*a.angleRate s*Real.sin (θ s)) (uIcc 0 z) :=
    (continuousOn_const.mul cc).sub ((continuousOn_const.mul ca).mul cs)
  have cy : ContinuousOn (fun s => a.Ldot*Real.sin (θ s) +
      a.L*a.angleRate s*Real.cos (θ s)) (uIcc 0 z) :=
    (continuousOn_const.mul cs).add ((continuousOn_const.mul ca).mul cc)
  have hx₀ : a.rateX θ X 0 = 0 := by simp [rateX,hF,hA,hX]
  have hy₀ : a.rateY θ Y 0 = 0 := by simp [rateY,hF,hA,hY]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
       (fun r hr => a.rateX_deriv (hs hr) (dθ r (hs hr)) (dX r (hs hr))) cx.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
       (fun r hr => a.rateY_deriv (hs hr) (dθ r (hs hr)) (dY r (hs hr))) cy.intervalIntegrable,
    hx₀, hy₀, sub_zero, sub_zero]
  exact ⟨rfl,rfl⟩

theorem endpoint_projection (hA : a.A 1 = 0) (θ X Y : ℝ → ℝ) :
    a.rateX θ X 1 * Real.cos (θ 1) + a.rateY θ Y 1 * Real.sin (θ 1) =
      -(X 1 * Real.cos (θ 1) + Y 1 * Real.sin (θ 1))/2 := by
  rw [rateX,rateY,hA]
  ring

#print axioms angle_deriv
#print axioms angle_integral
#print axioms rateX_deriv
#print axioms rateY_deriv
#print axioms rate_integral
#print axioms endpoint_projection

end MovingFrame
end LengthGrowth.RotatingFront.Rows.Join

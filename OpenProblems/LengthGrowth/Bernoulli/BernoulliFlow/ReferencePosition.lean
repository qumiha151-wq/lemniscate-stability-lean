import BernoulliFlow.ForceAtOrigin

/-! # The unique center for the limiting position equation -/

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

open Smoothing (slice slice_eq Family)
variable {c : ForwardImmersion} {s t : ℝ}

def modelT (x : ℝ) := Model.T (rho*x)
def modelX (x : ℝ) := rho⁻¹ • Model.X (rho*x)

theorem modelT_unit (x : ℝ) : ‖modelT x‖=1 := Model.unit _
theorem modelT_ne (x : ℝ) : modelT x ≠ 0 := norm_ne_zero_iff.mp (by rw [modelT_unit];norm_num)

theorem modelX_d (x : ℝ) : HasDerivAt modelX (modelT x) x := by
  apply (((Model.X_d (rho*x)).scomp x (hasDerivAt_const_mul rho)).const_smul rho⁻¹).congr_deriv
  rw [inv_smul_smul₀ rho_pos.ne'];rfl

theorem modelT_d (x : ℝ) :
    HasDerivAt modelT ((K x:ℂ)*(Complex.I*modelT x)) x := by
  apply ((Model.T_d (rho*x)).scomp x (hasDerivAt_const_mul rho)).congr_deriv
  rw [show K x=rho*Model.K (rho*x) by rfl,Complex.ofReal_mul,Complex.real_smul,modelT]
  ring

theorem modelX_zero : modelX 0=0 := by
  have h := Model.X_odd 0
  rw [neg_zero] at h
  rw [modelX,mul_zero,neg_eq_self.mp h.symm,smul_zero]

def residualX (x : ℝ) := -(baseF x:ℂ)*(Complex.I*modelT x)+(baseV x:ℂ)*modelT x-
    (baseRate:ℂ)*modelX x

theorem residual_d (x : ℝ) : HasDerivAt residualX 0 x := by
  apply (((((baseFd x).ofReal_comp.neg).mul ((modelT_d x).const_mul Complex.I)).add
    ((baseVd x).ofReal_comp.mul (modelT_d x))).sub
    ((modelX_d x).const_mul (baseRate:ℂ))).congr_deriv
  rw [Pi.neg_apply]
  push_cast
  linear_combination -((baseF x:ℂ)*(K x:ℂ)*modelT x) * Complex.I_sq

theorem model_balance (x : ℝ) :
    -(baseF x:ℂ)*(Complex.I*modelT x)+(baseV x:ℂ)*modelT x=(baseRate:ℂ)*modelX x := by
  have h := is_const_of_deriv_eq_zero (f:=residualX)
    (fun t => (residual_d t).differentiableAt) (fun t => (residual_d t).deriv) x 0
  have u := K_odd 0
  rw [neg_zero] at u
  have z : residualX 0=0 := by simp [residualX,baseF,baseV,neg_eq_self.mp u.symm,modelX_zero]
  exact sub_eq_zero.mp (h.trans z)
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.modelT_d
#print axioms BernoulliFlow.Evolution.model_balance

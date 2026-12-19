import BernoulliFlow.PositionLimit

/-! # Unit-length moving and fixed Frenet frames -/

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

open Smoothing (Frame dx)

def movingFrame (c : ForwardImmersion) : Frame where
  k := movingJ c
  T t x := dir c t (tau*x)
  norm t x := dir_unit c t _
  turn t x := by
    rw [moving0]
    apply ((dir_space c t (tau*x)).scomp x (hasDerivAt_const_mul tau)).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_mul,mul_assoc]

def fixedFrame (b : ℝ) (u : ℂ) (p : ‖u‖=1) : Frame where
  k := fixedJ b
  T _ x := u*modelT (tau*x+b)
  norm _ x := by rw [norm_mul,p,modelT_unit,mul_one]
  turn t x := by
    rw [fixed0]
    apply (((aligned_modelT b (tau*x)).scomp x (hasDerivAt_const_mul tau)).const_mul u).congr_deriv
    rw [Complex.real_smul,Complex.ofReal_mul]
    ring

def path (c : ForwardImmersion) (t x : ℝ) := tau⁻¹ • pos c t (tau*x)
def target (b : ℝ) (u : ℂ) (x : ℝ) := tau⁻¹ • (u*modelX (tau*x+b))

theorem path_d (c : ForwardImmersion) : dx (path c)=(movingFrame c).T := by
  funext t x
  exact (show HasDerivAt (path c t) (dir c t (tau*x)) x from by
    apply (((pos_space c t (tau*x)).scomp x (hasDerivAt_const_mul tau)).const_smul tau⁻¹).congr_deriv
    rw [inv_smul_smul₀ tp.ne']).deriv

theorem target_d (b : ℝ) (u : ℂ) (p : ‖u‖=1) :
    dx (fun _ => target b u)=(fixedFrame b u p).T := by
  funext t x
  exact (show HasDerivAt (target b u) (u*modelT (tau*x+b)) x from by
    apply ((((aligned_modelX b (tau*x)).const_mul u).scomp x (hasDerivAt_const_mul tau)).const_smul
      tau⁻¹).congr_deriv
    rw [inv_smul_smul₀ tp.ne']).deriv

theorem path_eq (c : ForwardImmersion) (t x : ℝ) :
    path c t x=unitCurve (profile c t) (x+offset c t/tau) := by
  let g := slice c t
  change tau⁻¹ • ((g.length/tau)⁻¹ • g.position
    (g.arclengthInverse (g.length/tau*(tau*x+offset c t))))=
    g.length⁻¹ • g.position (g.arclengthInverse (g.length*(x+offset c t/tau)))
  rw [smul_smul,show tau⁻¹*(g.length/tau)⁻¹=g.length⁻¹ by field_simp [tp.ne'],
    show g.length/tau*(tau*x+offset c t)=g.length*(x+offset c t/tau) by
      field_simp [tp.ne']]

theorem target_eq (b : ℝ) (u : ℂ) (x : ℝ) :
    target b u x=Model.ell⁻¹ • (u*Model.X (Model.ell*x+rho*b)) := by
  rw [target,modelX,mul_smul_comm,smul_smul,mul_add,←mul_assoc,
    show rho*tau=Model.ell from rho_eq,show tau⁻¹*rho⁻¹=Model.ell⁻¹ by
      rw [←show rho*tau=Model.ell from rho_eq,mul_inv_rev]]
end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.path_eq
#print axioms BernoulliFlow.Evolution.target_eq
#print axioms BernoulliFlow.Evolution.path_d
#print axioms BernoulliFlow.Evolution.target_d

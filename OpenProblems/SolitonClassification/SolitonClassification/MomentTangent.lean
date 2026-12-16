import SolitonClassification.MomentFrenet
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images
def plane (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
def det (v w : ℂ) := v.re*w.im - v.im*w.re

@[simp] theorem plane_re (x y : ℝ) : (plane x y).re=x := by simp [plane]
@[simp] theorem plane_im (x y : ℝ) : (plane x y).im=y := by simp [plane]

theorem plane_rate {f g : ℝ → ℝ} {u v t : ℝ}
    (a : HasDerivAt f u t) (b : HasDerivAt g v t) :
    HasDerivAt (fun s => plane (f s) (g s)) (plane u v) t :=
  a.ofReal_comp.add (b.ofReal_comp.mul_const Complex.I)

theorem det_cont : Continuous (fun v : ℂ × ℂ => det v.1 v.2) := by
  unfold det
  fun_prop

theorem parallel (z w : ℂ) (r : ℝ) (h : w=r • z) : det z w=0 := by
  rw [h,Complex.real_smul]
  simp [det]
  ring

theorem parallel_trans {a b c : ℂ} (n : b.re^2+b.im^2=1)
    (h : det a b=0) (g : det b c=0) : det a c=0 := by
  unfold det at *
  linear_combination (b.re*c.re+b.im*c.im)*h+(a.re*b.re+a.im*b.im)*g-
    (a.re*c.im-a.im*c.re)*n

def pos (c : ClosedUnitFrenetCurve) (s : ℝ) := plane (c.x s) (c.y s)
def tangent (c : ClosedUnitFrenetCurve) (s : ℝ) := plane (c.tx s) (c.ty s)
variable (c : ClosedUnitFrenetCurve)

theorem pos_rate (s : ℝ) : HasDerivAt (pos c) (tangent c s) s :=
  plane_rate (c.dx s) (c.dy s)

theorem pos_cont : Continuous (pos c) :=
  continuous_iff_continuousAt.mpr fun s => (pos_rate c s).continuousAt

theorem tangent_cont : Continuous (tangent c) :=
  continuous_iff_continuousAt.mpr fun s =>
    (plane_rate (c.dtx s) (c.dty s)).continuousAt

theorem pos_periodic : Function.Periodic (pos c) c.period :=
  fun s => by simp only [pos,c.periodic_x s,c.periodic_y s]

theorem unit (s : ℝ) : (tangent c s).re^2+(tangent c s).im^2=1 := by
  simpa only [tangent,plane_re,plane_im] using c.unit s

theorem distinct : ∃ t, pos c t≠pos c 0 := by
  by_contra! d
  have e : pos c=fun _ => pos c 0 := funext d
  have q := (pos_rate c 0).deriv
  rw [e,deriv_const] at q
  have a := unit c 0
  rw [←q] at a
  norm_num at a

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.parallel_trans
#print axioms ClosedSimilarity.ShapeMoments.Images.pos_rate
#print axioms ClosedSimilarity.ShapeMoments.Images.distinct

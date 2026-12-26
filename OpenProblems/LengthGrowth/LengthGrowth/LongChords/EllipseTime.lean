import LengthGrowth.LongChords.PhaseNecessity

/-! # The exact phase period and the smooth inverse angle of an ellipse -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

structure Axes where
  v : ℂ
  w : ℂ
  indep : v.re*w.im-v.im*w.re ≠ 0

namespace Axes
variable (Z : Axes)

def path (u : ℝ) : ℂ := Z.v*(cos u:ℂ)+Z.w*(sin u:ℂ)
def vel (u : ℝ) : ℂ := Z.v*(-(sin u:ℂ))+Z.w*(cos u:ℂ)

theorem dz (u : ℝ) : HasDerivAt Z.path (Z.vel u) u := by
  apply (((hasDerivAt_cos u).ofReal_comp.const_mul Z.v).add
    ((hasDerivAt_sin u).ofReal_comp.const_mul Z.w)).congr_deriv
  rw [Complex.ofReal_neg];rfl

theorem dv (u : ℝ) : HasDerivAt Z.vel (-Z.path u) u := by
  apply (((hasDerivAt_sin u).ofReal_comp.neg.const_mul Z.v).add
    ((hasDerivAt_cos u).ofReal_comp.const_mul Z.w)).congr_deriv
  simp only [path,Complex.ofReal_neg];ring

theorem regular (u : ℝ) : Z.vel u ≠ 0 := by
  intro z
  have i := congrArg Complex.re z
  have j := congrArg Complex.im z
  simp only [vel,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,
    Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,Complex.zero_im] at i j
  have l : (Z.v.re*Z.w.im-Z.v.im*Z.w.re)*sin u=0 := by
    linear_combination Z.w.re*j-Z.w.im*i
  have k : (Z.v.re*Z.w.im-Z.v.im*Z.w.re)*cos u=0 := by
    linear_combination Z.v.re*j-Z.v.im*i
  have s := sin_sq_add_cos_sq u
  rw [(mul_eq_zero.mp l).resolve_left Z.indep,(mul_eq_zero.mp k).resolve_left Z.indep] at s
  norm_num at s

def metric (u : ℝ) := ‖Z.vel u‖^2

theorem mp (u : ℝ) : 0<Z.metric u := sq_pos_of_pos (norm_pos_iff.mpr (Z.regular _))

theorem mper : Function.Periodic Z.metric (2*π) :=
  fun s => by simp only [metric,vel,sin_add_two_pi,cos_add_two_pi]

def size := ‖Z.v‖^2+‖Z.w‖^2
def dot := Z.v.re*Z.w.re+Z.v.im*Z.w.im

theorem sp : 0<Z.size := by
  have := Z.mp 0
  simp only [metric,vel,sin_zero,cos_zero,Complex.ofReal_zero,Complex.ofReal_one,neg_zero,
    mul_zero,mul_one,zero_add] at this
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) this

theorem metric_eq (u : ℝ) :
    Z.metric u=‖Z.v‖^2*sin u^2+‖Z.w‖^2*cos u^2-2*Z.dot*sin u*cos u := by
  simp only [metric,dot,vel,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

def primitive (u : ℝ) := (Z.size*u+(‖Z.w‖^2-‖Z.v‖^2)*sin u*cos u)/2-Z.dot*sin u^2

theorem primitive_deriv (u : ℝ) : HasDerivAt Z.primitive (Z.metric u) u := by
  apply (((((hasDerivAt_id' u).const_mul Z.size).add
    (((hasDerivAt_sin u).const_mul (‖Z.w‖^2-‖Z.v‖^2)).mul (hasDerivAt_cos u))).div_const 2).sub
      (((hasDerivAt_sin u).pow 2).const_mul Z.dot)).congr_deriv
  rw [Z.metric_eq]
  norm_num [size]
  linear_combination -(‖Z.v‖^2+‖Z.w‖^2)/2*sin_sq_add_cos_sq u

end Axes
end Similarity

end

/-! ## Exact phase per turn and a smooth inverse parametrization -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Similarity

namespace Axes
variable (Z : Axes)
def pace (r u : ℝ) := (r*Z.metric u)⁻¹

theorem choose_clock (h : 0<r) :
    ∃ c : Clock (Z.pace r) (2*π), c.T=r*π*Z.size := by
  have w : Continuous Z.metric :=
    (show Continuous Z.vel from continuous_iff_continuousAt.mpr
      fun s => (Z.dv s).continuousAt).norm.pow 2
  have v (u) := mul_pos h (Z.mp u)
  obtain ⟨c⟩ := clock (v:=Z.pace r) (by positivity : 0<2*π)
    ((continuous_const.mul w).inv₀ (fun s => (v s).ne'))
    (fun s => inv_pos.mpr (v s)) (fun s => by simp only [pace,Z.mper s])
  refine ⟨c,?_⟩
  let f (u) := r*Z.primitive (c.e u)-u
  have d (u) : HasDerivAt f 0 u := by
    apply ((((Z.primitive_deriv (c.e u)).comp u (c.d u)).const_mul r).sub
      (hasDerivAt_id' u)).congr_deriv
    unfold pace
    rw [←mul_assoc,mul_inv_cancel₀ (v _).ne',sub_self]
  have e := is_const_of_deriv_eq_zero (f:=f) (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) (0+c.T) 0
  simp only [f,show c.e c.T=2*π by simpa only [zero_add,c.start] using c.period 0,c.start,zero_add,primitive,sin_two_pi,cos_two_pi,sin_zero,cos_zero] at e
  linarith only [e]

theorem smooth (h : 0<r) (c : Clock (Z.pace r) (2*π)) :
    ContDiff ℝ ∞ (fun x => c.e x) := by
  have d : Differentiable ℝ (fun x => c.e x) := fun s => (c.d s).differentiableAt
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa using d.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨d,by simp,?_⟩
    rw [show deriv (fun x => c.e x)=(fun x => Z.pace r (c.e x)) from funext (fun s => (c.d s).deriv)]
    have v : ContDiff ℝ (n:ℕ∞ω) Z.vel := (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).neg).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos))
    exact (contDiff_const.mul ((v.comp ih).norm_sq ℝ)).inv (fun s => (mul_pos h (Z.mp _)).ne')

end Axes
end Similarity

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Similarity.Axes.regular
#print axioms LengthGrowth.LongChords.Similarity.Axes.primitive_deriv
#print axioms LengthGrowth.LongChords.Similarity.Axes.choose_clock
#print axioms LengthGrowth.LongChords.Similarity.Axes.smooth

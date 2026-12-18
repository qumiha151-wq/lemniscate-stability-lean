import SolitonClassification.Turning.Window

/-! # Two polynomial kernels and the uniform estimates -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

/-- Even averaging and odd regression are evaluated by the same
identity, with an unscaled polynomial on each half of the window. -/
def quad (h t : ℝ) := (h-t)^2
def quadD (h t : ℝ) := 2*(t-h)
def two (_ : ℝ) : ℝ := 2

def cubic (h t : ℝ) := 2*h^3-3*h^2*t+t^3
def cubicD (h t : ℝ) := 3*(t^2-h^2)
def six (t : ℝ) := 6*t

@[fun_prop] theorem cq (h : ℝ) : Continuous (quad h) := by unfold quad;fun_prop
@[fun_prop] theorem ct : Continuous two := continuous_const
@[fun_prop] theorem cc (h : ℝ) : Continuous (cubic h) := by unfold cubic;fun_prop
@[fun_prop] theorem cs : Continuous six := by unfold six;fun_prop

theorem quad_kernel (h : ℝ) : Kernel h (quad h) (quadD h) two := by
  refine ⟨?_,?_,ct,?_,?_⟩
  · intro t
    apply (((hasDerivAt_id' t).const_sub h).pow 2).congr_deriv
    unfold quadD;push_cast;ring
  · intro t
    apply (((hasDerivAt_id' t).sub_const h).const_mul 2).congr_deriv
    unfold two;ring
  · unfold quad;ring
  · unfold quadD;ring

theorem cubic_kernel (h : ℝ) : Kernel h (cubic h) (cubicD h) six := by
  refine ⟨?_,?_,cs,?_,?_⟩
  · intro t
    have i := hasDerivAt_id' t
    apply (((i.const_mul (3*h^2)).const_sub (2*h^3)).add (i.pow 3)).congr_deriv
    unfold cubicD;push_cast;ring
  · intro t
    apply ((((hasDerivAt_id' t).pow 2).sub_const (h^2)).const_mul 3).congr_deriv
    unfold six;push_cast;ring
  · unfold cubic;ring
  · unfold cubicD;ring

theorem cub_pos {h t : ℝ} (p : 0 ≤ h) (u : 0 ≤ t) : 0 ≤ cubic h t := by
  rw [show cubic h t = (h-t)^2*(2*h+t) by unfold cubic;ring]
  positivity

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem two_norm (h : ℝ) : 2*(∫ t in (0:ℝ)..h, two t^2) = 8*h := by
  unfold two;rw [intervalIntegral.integral_const,smul_eq_mul];ring

theorem six_norm (h : ℝ) : 2*(∫ t in (0:ℝ)..h, six t^2) = 24*h^3 := by
  have j (t : ℝ) : HasDerivAt (fun x => 12*x^3) (six t^2) t := by
    apply (((hasDerivAt_id' t).pow 3).const_mul 12).congr_deriv
    unfold six;push_cast;ring
  rw [primitive (g:=fun t => six t^2) j (cs.fun_pow 2)]
  ring

theorem quad_norm (h : ℝ) : 2*(∫ t in (0:ℝ)..h, quad h t^2) = 2*h^5/5 := by
  have j (t : ℝ) : HasDerivAt (fun x => -((h-x)^5/5)) (quad h t^2) t := by
    apply (((((hasDerivAt_id' t).const_sub h).pow 5).div_const 5).neg).congr_deriv
    unfold quad;push_cast;ring
  rw [primitive (g:=fun t => quad h t^2) j ((cq h).fun_pow 2)]
  ring

theorem cubic_area (h : ℝ) : (∫ t in (0:ℝ)..h,cubic h t) = 3*h^4/4 := by
  let p (t : ℝ) := 2*h^3*t-1.5*h^2*t^2+t^4/4
  have j (t : ℝ) : HasDerivAt p (cubic h t) t := by
    have r := hasDerivAt_id' t
    apply (((r.const_mul (2*h^3)).sub ((r.pow 2).const_mul (1.5*h^2))).add
      ((r.pow 4).div_const 4)).congr_deriv
    unfold cubic;push_cast;ring
  rw [primitive j (cc h)];unfold p;ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem cubic_norm (h : ℝ) : 2*(∫ t in (0:ℝ)..h,cubic h t^2) = 66*h^7/35 := by
  let p (t : ℝ) := 4*h^6*t-6*h^5*t^2+3*h^4*t^3+h^3*t^4-6/5*h^2*t^5+t^7/7
  have j (t : ℝ) : HasDerivAt p (cubic h t^2) t := by
    have r := hasDerivAt_id' t
    have a := (r.const_mul (4*h^6)).sub ((r.pow 2).const_mul (6*h^5))
    have b := (a.add ((r.pow 3).const_mul (3*h^4))).add ((r.pow 4).const_mul (h^3))
    apply ((b.sub ((r.pow 5).const_mul (6/5*h^2))).add
      ((r.pow 7).div_const 7)).congr_deriv
    unfold cubic;push_cast;ring
  rw [primitive (g:=fun t => cubic h t^2) j ((cc h).fun_pow 2)]
  unfold p
  ring

namespace Jet
variable {k v a : ℝ → ℝ} (z : Jet k v a)
include z

theorem even_window (h s : ℝ) :
    sample h 1 two k s - sample h 1 (quad h) a s = 4*h*k s := by
  rw [z.combine (quad_kernel h)];unfold quad quadD;ring

theorem odd_window (h s : ℝ) :
    sample h (-1) six k s - sample h (-1) (cubic h) a s = 4*h^3*v s := by
  rw [z.combine (cubic_kernel h)];unfold cubic cubicD;ring
end Jet

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Jet
variable {k v a : ℝ → ℝ} (z : Jet k v a)
include z

theorem short_control (s : ℝ) :
    0.92*|k s| ≤ 1.357*raw k+0.0161*raw a := by
  have p : (0.23:ℝ) ≤ π := by linarith [pi_gt_three]
  have i := sample_bound z.pk z.ck ct (σ:=1) (by norm_num) (by norm_num) p
    (M:=1.357) (by norm_num) (by rw [two_norm];norm_num) s
  have j := sample_bound z.pa z.ca (cq 0.23) (σ:=1) (by norm_num) (by norm_num) p
    (M:=0.0161) (by norm_num) (by rw [quad_norm];norm_num) s
  have e := (abs_sub _ _).trans (add_le_add i j)
  rw [z.even_window,abs_mul,abs_of_pos (show (0:ℝ)<4*0.23 by norm_num)] at e
  linarith only [e]

theorem middle_control (s : ℝ) :
    0.9765625*|v s| ≤ 2.421*raw k+0.266*raw a := by
  have p : (0.625:ℝ) ≤ π := by linarith [pi_gt_three]
  have i := sample_bound z.pk z.ck cs (σ:=-1) (by norm_num) (by norm_num) p
    (M:=2.421) (by norm_num) (by rw [six_norm];norm_num) s
  have j := sample_bound z.pa z.ca (cc 0.625) (σ:=-1) (by norm_num) (by norm_num) p
    (M:=0.266) (by norm_num) (by rw [cubic_norm];norm_num) s
  have e := (abs_sub _ _).trans (add_le_add i j)
  rw [z.odd_window,abs_mul,abs_of_pos (show (0:ℝ)<4*0.625^3 by norm_num)] at e
  linarith only [e]

end Jet

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Near
variable {k v a : ℝ → ℝ} (z : Near k v a)
include z

theorem second : raw (fun t => a t-accel t) ≤ 13.05 := by
  have l (s : ℝ) : |k s-wave s| ≤ 1 := by
    linarith only [z.jet.short_control s,z.fit,z.accel_bound z.preliminary]
  linarith only [z.accel_bound l]

theorem point (s : ℝ) : |k s-wave s| ≤ 0.94 := by
  linarith only [z.jet.short_control s,z.fit,z.second]

theorem velocity (s : ℝ) : |v s-slope s| ≤ 4.75 := by
  linarith only [z.jet.middle_control s,z.fit,z.second]

theorem long_sample (s : ℝ) :
    |sample 1.1 (-1) six k s-sample 1.1 (-1) six wave s| ≤ 2.7 := by
  have p : (1.1:ℝ) ≤ π := by linarith [pi_gt_three]
  rw [←sample_sub z.ck wave_c cs]
  have q := z.jet
  have i := sample_bound q.pk q.ck cs (σ:=-1) (by norm_num) (by norm_num) p
    (M:=5.653) (by norm_num) (by rw [six_norm];norm_num) s
  linarith only [i,z.fit]

theorem long_stress (s : ℝ) :
    |sample 1.1 (-1) (cubic 1.1) (residual k a) s| ≤ 5.87 := by
  have p : (1.1:ℝ) ≤ π := by linarith [pi_gt_three]
  have i := sample_bound z.pr (residual_c z.ck z.ca) (cc 1.1)
    (σ:=-1) (by norm_num) (by norm_num) p (M:=1.918) (by norm_num)
    (by rw [cubic_norm];norm_num) s
  linarith only [i,z.stress]

end Near

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.quad_kernel
#print axioms ClosedSimilarity.Turning.cubic_kernel
#print axioms ClosedSimilarity.Turning.cub_pos
#print axioms ClosedSimilarity.Turning.six_norm
#print axioms ClosedSimilarity.Turning.quad_norm
#print axioms ClosedSimilarity.Turning.cubic_area
#print axioms ClosedSimilarity.Turning.cubic_norm
#print axioms ClosedSimilarity.Turning.Jet.even_window
#print axioms ClosedSimilarity.Turning.Jet.odd_window
#print axioms ClosedSimilarity.Turning.Jet.short_control
#print axioms ClosedSimilarity.Turning.Jet.middle_control
#print axioms ClosedSimilarity.Turning.Near.point
#print axioms ClosedSimilarity.Turning.Near.velocity
#print axioms ClosedSimilarity.Turning.Near.long_sample
#print axioms ClosedSimilarity.Turning.Near.long_stress

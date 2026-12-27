import LengthGrowth.LongChords.PhysicalConvergence

/-! # Fixed-scale position averages in the bending coordinate -/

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
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

theorem local_to_total (p : Periodic f) (i : Continuous f) (m : ∀ x,0≤f x)
    (l : 0<s) (j : s≤1) (x) : avg s f x≤total f/s := by
  apply div_le_div_of_nonneg_right _ l.le
  have r := intervalIntegral.integral_mono_interval (le_refl x) (le_add_of_nonneg_right l.le)
    (add_le_add_right j x) (Eventually.of_forall m) (i.intervalIntegrable x (x+1) (μ:=volume))
  rw [p.intervalIntegral_add_eq _ 0,zero_add] at r
  exact r

theorem oscill (i : Continuous (deriv f)) (j : Differentiable ℝ f)
    (p : Periodic (fun y => |deriv f y|)) (l : y∈Icc x (x+1)) :
    |f y-f x|≤total (fun y => |deriv f y|) := by
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (j t).hasDerivAt)
    (i.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs l.1).trans
  have r := intervalIntegral.integral_mono_interval (le_refl x) l.1 l.2
    (Eventually.of_forall (fun u => abs_nonneg (deriv f u))) (i.abs.intervalIntegrable x (x+1) (μ:=volume))
  rw [p.intervalIntegral_add_eq _ 0,zero_add] at r
  exact r

theorem gauge (p : Periodic w.q) (l : total w.q=0) (x) :
    |w.q x|≤d := by
  have k := avg_close (x:=x) (m:=w.q x) zero_lt_one w.dq.continuous
    (fun _ e => (oscill w.cq w.dq w.trper e).trans w.transport)
  simpa only [avg,p.intervalIntegral_add_eq x 0,zero_add,div_one,show (∫ u in 0..1,w.q u)=0 from l,
    zero_sub,abs_neg] using k

end Frame
end Recovery

end

/-! ## A uniform flux estimate at a fixed resolution -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

theorem cost_top (l : 2*h≤1) (x) : 2*w.localCost x≤C+d/(2*h) := by
  have i := mul_pos (by norm_num : (0:ℝ)<2) w.hpos
  have e : avg (2*h) w.a x≤d/(2*h) :=
    (local_to_total w.aper w.ca w.a0 i l x).trans (div_le_div_of_nonneg_right w.budget i.le)
  have k : w.localCost x^2≤C*avg (2*h) w.a x :=
    avg_square i w.cpos w.cr w.cg w.ca w.c0 w.a0 w.cost (w.mass x)
  have z := weighted_young w.cpos.le (avg_nonneg i w.a0 x) k 1 1
  linarith only [z,e]

theorem flux_top (l : 2*h≤1) (p : Periodic w.q) (v : total w.q=0) (x) :
    |w.flux x|≤4*C*d+3*(C+d/(2*h)) := by
  have i := mul_pos (by norm_num : (0:ℝ)<2) w.hpos
  have e : w.localTV x≤d/(2*h) :=
    (local_to_total w.trper w.cq.abs (fun _ => abs_nonneg _) i l x).trans
      (div_le_div_of_nonneg_right w.transport i.le)
  rw [le_div_iff₀ i] at e
  have a : |w.q x*w.P x|≤d*(2*C) := by
    rw [abs_mul]
    exact mul_le_mul (w.gauge p v x) (w.p_abs x) (abs_nonneg _) w.dpos
  have j := abs_sub_abs_le_abs_sub (w.flux x) (w.q x*w.P x)
  linarith only [j,w.flux_error x,w.cost_top l x,a,mul_le_mul_of_nonneg_left e w.cpos.le]

end Frame
end Recovery

end

/-! ## Approximation of the position at a fixed scale -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frame
variable (w : Frame h ε C d)

theorem increment_X (i : y∈Icc x (x+2*h)) : |w.X y-w.X x|≤2*h*C :=
  (w.increment w.cZ w.dx w.cg w.c0 w.zbd i).trans
    (mul_le_mul_of_nonneg_left (w.mass x) (mul_pos (by norm_num) w.hpos).le)

theorem spatial_modulus (i : dist x y≤2*h) : dist (w.X x) (w.X y)≤2*h*C := by
  rw [Real.dist_eq,abs_le] at i
  rw [Real.dist_eq]
  rcases le_total x y with e|e
  · rw [abs_sub_comm]
    exact w.increment_X ⟨e,by linarith only [i.1]⟩
  · exact w.increment_X ⟨e,by linarith only [i.2]⟩

theorem smooth_close (x) : dist (avg h (avg h w.X) x) (w.X x)≤2*h*C := by
  rw [Real.dist_eq]
  apply avg_close w.hpos (avg_cont w.cX h)
  intro y i
  exact avg_close w.hpos w.cX (fun z j => w.increment_X
    ⟨i.1.trans j.1,by linarith only [i.2,j.2]⟩)

end Frame
end Recovery

end

/-! ## Taking the same fixed average of position and velocity -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {I₁ : Set ℝ}

def smooth (h : ℝ) (F : ℝ → ℝ → ℝ) (t x : ℝ) := avg h (F t) x

theorem smooth_continuous (j : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (smooth h F)) := by
  have n := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) (f:=fun z : ℝ × ℝ => fun y => F z.1 (z.2+y))
    (j.comp (show Continuous (fun x : (ℝ × ℝ) × ℝ => (x.1.1,x.1.2+x.2)) by fun_prop))
    (continuous_const (y:=h))
  apply (n.div_const h).congr
  rintro ⟨s,x⟩
  exact congrArg (· / h) (shifted _ _ _).symm

theorem Family.smooth (j : Family I₁ F U) (h : ℝ) :
    Family I₁ (smooth h F) (smooth h U) := by
  refine ⟨smooth_continuous j.joint,smooth_continuous j.jointU,j.domain,?_⟩
  intro t i x
  exact (hasDerivAt_intervalIntegral_of_continuousOn (F:=F) (D:=U)
    (a:=x) (b:=x+h) j.domain j.joint.continuousOn j.jointU.continuousOn
    (fun s i x _ => j.material s i x) i).div_const _

end Evolution
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frame.gauge
#print axioms LengthGrowth.LongChords.Recovery.Frame.flux_top
#print axioms LengthGrowth.LongChords.Recovery.Frame.spatial_modulus
#print axioms LengthGrowth.LongChords.Recovery.Frame.smooth_close
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Family.smooth

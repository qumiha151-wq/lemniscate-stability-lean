import SolitonClassification.NearMinimum.UniqueMark

/-! # The physical radial scale and control of distant secants -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

theorem shifted_loss (g : Vanishing P) (j : ∀ᶠ n in atTop, u n∈core (P n))
    (k : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => widthLoss (P n) (u n+r n) (Winding.span/2) (Excess.inward (P n)))
      atTop (𝓝 0) := by
  obtain ⟨C,b⟩ := g.critical.narrow.exists
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ (g.physical_loss b)
  · have a := mul_pos (pos (P n) (u n+r n)) (_root_.half_pos span_pos)
    exact waste_nn _ (inward_norm _) ((sub_le_self _ a.le).trans (le_add_of_nonneg_right a.le))
  have a := k.abs
  rw [abs_zero] at a
  filter_upwards [j,a.eventually_lt_const (_root_.half_pos margin_pos),
    g.high.eventually_ge_atTop 1,clearance g b] with n v l h w
  have d := fits h (u n+r n)
  have y := le_mul_of_one_le_left margin_pos.le h
  rw [←period_waste]
  apply waste_mono _ (inward_norm _)
  · linarith only [v.1,w.1,d,y,(abs_lt.mp l).1]
  linarith only [v.2,w.2,d,y,(abs_lt.mp l).2]

theorem shifted_tangent (g : Vanishing P) (h : Short P Y W)
    (j : ∀ᶠ n in atTop, u n∈core (P n)) (k : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (P n).T (u n+r n)) atTop (𝓝 (-W 0)) :=
  (test_of_loss (_root_.half_pos span_pos) (fun n => inward_norm (P n))
    (h.conv.value 0).neg h.conv.gen (shifted_loss g j k)).tangent

end

/-! ## Uniform control of every physical secant on the interior return -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

theorem secant {E : ℂ} (l : ∀ z∈core p, dist (p.T z) E≤ε)
    (j : x∈core p) (k : t∈core p) :
    ‖p.X t-p.X x-↑(t-x)*E‖≤ε*|t-x| := by
  have c : Convex ℝ (core p) := convex_Icc _ _
  have h := c.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun a => p.X a-(a:ℂ)*E) (f':=fun a => p.T a-E) (C:=ε) ?_ ?_ j k
  · rw [show p.X t-↑t*E-(p.X x-↑x*E)=p.X t-p.X x-↑(t-x)*E by push_cast;ring,
      Real.norm_eq_abs] at h
    exact h
  · intro a _
    have m := (p.c.lowBendingCurve.curve_deriv a).sub
      ((Complex.ofRealCLM.hasDerivAt).mul_const E)
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] at m
    exact m.hasDerivWithinAt
  exact fun a i => by rw [←dist_eq_norm];exact l a i

theorem side_secant {E : ℂ} (l : ∀ z∈core p, dist (p.T z) E≤ε)
    (i : e^2=1) (h : 0<t) (j : x∈core p) (k : x+e*t∈core p) :
    dist ((p.X (x+e*t)-p.X x)/(t:ℂ)) ((e:ℂ)*E) ≤ ε := by
  have a := secant l j k
  have b : |e|=1 := by rw [←Real.sqrt_sq_eq_abs,i,Real.sqrt_one]
  rw [add_sub_cancel_left,abs_mul,b,one_mul,abs_of_pos h,Complex.ofReal_mul] at a
  rw [dist_eq_norm,div_sub' (Complex.ofReal_ne_zero.mpr h.ne'),norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos h,div_le_iff₀ h]
  rwa [mul_left_comm (t:ℂ),←mul_assoc]

end

/-! ## The inverse cube root scale on either outward ray -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial

def shrink (s : ℝ) := ((1+s)^((1:ℝ)/3))⁻¹
def base (x e s : ℝ) := x+e*s
def scaled (p : Profile) (x e s : ℝ) := rescale (e*shrink s) (jet p (base x e s))
def reference (s : ℝ) := line (s/(1+s))

theorem shrink_pos (l : 0≤s) : 0<shrink s :=
  inv_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)

theorem cube (l : 0≤s) : shrink s^3=(1+s)⁻¹ := by
  rw [shrink,inv_pow,←Real.rpow_mul_natCast (by linarith : 0≤1+s)]
  norm_num

theorem signed_cube (i : e^2=1) (l : 0≤s) : (e*shrink s)^3=e/(1+s) := by
  rw [mul_pow,cube l,pow_succ e,i,one_mul,div_eq_mul_inv]

theorem large (h : Tendsto u atTop atTop) : Tendsto (fun n => 1+u n) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) h

theorem fade (h : Tendsto u atTop atTop) :
    Tendsto (fun n => shrink (u n)) atTop (𝓝 0) :=
  ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp (large h)).inv_tendsto_atTop

theorem ratio (h : Tendsto u atTop atTop) :
    Tendsto (fun n => u n/(1+u n)) atTop (𝓝 1) := by
  have k := ((large h).inv_tendsto_atTop).const_sub 1
  rw [sub_zero] at k
  apply k.congr'
  filter_upwards [h.eventually_gt_atTop 0] with n i
  have v : 0<1+u n := by positivity
  rw [Pi.inv_apply]
  field_simp
  ring

theorem reference_end (h : Tendsto u atTop atTop) :
    Tendsto (fun n => reference (u n)) atTop (𝓝 Spiral.axis) := by
  rw [tendsto_pi_nhds]
  intro j
  fin_cases j <;> simp only [reference,line,Spiral.axis] <;>
    first | exact tendsto_const_nhds | exact ratio h

end Radial

end

/-! ## The position follows its outward direction even at intermediate distances -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
structure Far (P : ℕ → Profile) (Y W : ℝ → ℂ) (y u : ℕ → ℝ) (e : ℝ) : Prop where
  center : MarkedReturn P Y W y
  sign : e^2=1
  grows : Tendsto u atTop atTop
  zone : ∀ᶠ n in atTop, base (y n) e (u n) ∈ core (P n)

namespace Far
variable (g : Far P Y W y u e)
include g

theorem sub (k : Tendsto φ atTop atTop) :
    Far (P ∘ φ) Y W (y ∘ φ) (u ∘ φ) e :=
  ⟨g.center.sub k,g.sign,g.grows.comp k,k.eventually g.zone⟩

theorem direction :
    Tendsto (fun n => ((P n).X (base (y n) e (u n))-(P n).X (y n))/(u n:ℂ))
      atTop (𝓝 ((e:ℂ)*(-W 0))) := by
  rw [Metric.tendsto_nhds]
  intro ε i
  filter_upwards [g.zone,g.grows.eventually_gt_atTop 0,
    return_uniform g.center.small g.center.short (_root_.half_pos i)] with n j h b
  exact (side_secant (p:=P n) (fun s l => (b s l).le) g.sign h (g.center.mark n).1 j).trans_lt
    (_root_.half_lt_self i)

theorem position :
    Tendsto (fun n => (P n).X (base (y n) e (u n))/↑(1+u n:ℝ))
      atTop (𝓝 ((e:ℂ)*(-W 0))) := by
  have k := g.center.position_zero.mul ((large g.grows).inv_tendsto_atTop.ofReal)
  have a := (g.direction.mul (ratio g.grows).ofReal).add k
  rw [Complex.ofReal_one,mul_one,zero_mul,add_zero] at a
  apply a.congr'
  filter_upwards [g.grows.eventually_gt_atTop 0] with n j
  have m := Complex.ofReal_ne_zero.mpr j.ne'
  simp only [Complex.ofReal_div,Pi.inv_apply,Complex.ofReal_inv]
  rw [div_mul_div_cancel₀ m]
  ring
end Far
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.shifted_loss
#print axioms ClosedSimilarity.Limits.NearMinimum.shifted_tangent
#print axioms ClosedSimilarity.Limits.NearMinimum.secant
#print axioms ClosedSimilarity.Limits.NearMinimum.side_secant
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.signed_cube
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.fade
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.reference_end
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Far.position

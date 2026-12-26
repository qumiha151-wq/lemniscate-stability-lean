import SolitonClassification.Excess.TangentExclusion
import SolitonClassification.Limits.NoWrap

/-! # Real angle sectors and the exact full turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

variable {θ : ℝ → ℝ}

theorem stay (c : Continuous θ) (j : a≤b) (m : θ a ∈ Ioo s t)
    (v : ∀ x ∈ Icc a b, θ x ≠ s ∧ θ x ≠ t) : θ b ∈ Ioo s t := by
  constructor
  · by_contra! i
    obtain ⟨x,h,k⟩ := intermediate_value_Icc' j c.continuousOn
      (show s ∈ Icc (θ b) (θ a) from ⟨i,m.1.le⟩)
    exact (v x h).1 k
  by_contra! i
  obtain ⟨x,h,k⟩ := intermediate_value_Icc j c.continuousOn
    (show t ∈ Icc (θ a) (θ b) from ⟨m.2.le,i⟩)
  exact (v x h).2 k

theorem stay_pi (c : Continuous θ) (j : a≤b) (m : θ a ∈ Ioo (-π) π)
    (v : ∀ x ∈ Icc a b, Limits.spin (θ x) ≠ -1) : θ b ∈ Ioo (-π) π := by
  refine stay c j m fun x i => ⟨fun h => v x i ?_,fun h => v x i ?_⟩
  · rw [h,spin_minus_pi]
  rw [h,spin_pi]

theorem signed_sector (z : σ^2=1) (m : t∈Ioo (-π) π)
    (b : 0<σ*(Limits.spin t).im) : t-σ*π ∈ Ioo (-π) π := by
  have r : (Limits.spin t).im=sin t := by
    rw [spin_eq,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_im];ring
  rw [r] at b
  rcases cases_sign z with k|k <;> subst σ
  · have u : 0<t := by
      by_contra! l
      exact (by simpa using b : 0<sin t).not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le l m.1.le)
    constructor <;> linarith only [u,m.2,pi_pos]
  have u : t<0 := by
    by_contra! l
    have h := Real.sin_nonneg_of_nonneg_of_le_pi l m.2.le
    linarith only [b,h]
  constructor <;> linarith only [u,m.1,pi_pos]

theorem antipode (z : σ^2=1) : Limits.spin (σ*π)= -1 := by
  rcases cases_sign z with h|h
  · rw [h,one_mul,spin_pi]
  rw [h,neg_one_mul,spin_minus_pi]

theorem opposite (z : σ^2=1) (x : ℝ) :
    Limits.spin (x-σ*π)= -Limits.spin x := by
  have h := spin_sub x (σ*π)
  rwa [antipode z,mul_neg,mul_one,neg_eq_iff_eq_neg] at h

theorem stay_sector (z : σ^2=1) (c : Continuous θ) (j : a≤b)
    (m : θ a ∈ Ioo (-π) π) (h : 0<σ*(Limits.spin (θ a)).im)
    (v : ∀ x ∈ Icc a b, Limits.spin (θ x) ≠ 1) : θ b-σ*π ∈ Ioo (-π) π := by
  refine stay_pi (θ:=fun t => θ t-σ*π) (c.sub continuous_const) j (signed_sector z m h) ?_
  intro x i
  rw [opposite z,Ne,neg_inj]
  exact v _ i

end Winding

end

/-! ## The lift of the physical tangent and its exact increment over one period -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

theorem unique_angle (h : a∈Ioo (-π) π) (k : b∈Ioo (-π) π)
    (u : Limits.spin a=Limits.spin b) : a=b := by
  have n : Limits.spin b≠0 := norm_ne_zero_iff.mp ((spin_unit _).trans_ne one_ne_zero)
  apply sub_eq_zero.mp
  apply spin_eq_one_near (by linarith only [h.1,k.2]) (by linarith only [h.2,k.1])
  exact mul_right_cancel₀ n ((spin_sub a b).trans (u.trans (one_mul _).symm))

theorem arg_in {z : ℂ} (h : 0<z.re) : z.arg∈Ioo (-π) π :=
  ⟨Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi _)
    (fun i => h.not_ge (Complex.arg_eq_pi_iff.mp i).1.le)⟩

theorem spin_arg {z : ℂ} (h : ‖z‖=1) : Limits.spin z.arg=z := by
  have k := Complex.norm_mul_exp_arg_mul_I z
  rwa [h,Complex.ofReal_one,one_mul] at k

def angle (p : Profile) (E : ℂ) (a b : ℝ) :=
  cumulative p.c.k b-cumulative p.c.k a+(aligned p E a).arg

theorem angle_cont (p : Profile) (E : ℂ) (a : ℝ) : Continuous (angle p E a) := by
  have c := continuous_iff_continuousAt.mpr fun t => (cumulative_d p.curvature_cont t).continuousAt
  exact (c.sub continuous_const).add continuous_const

theorem angle_init (p : Profile) (E : ℂ) (a : ℝ) : angle p E a a=(aligned p E a).arg := by
  rw [angle,sub_self,zero_add]

theorem aligned_unit (p : Profile) (i : ‖E‖=1) (x : ℝ) : ‖aligned p E x‖=1 := by
  rw [aligned,norm_mul,norm_neg,RCLike.norm_conj,i,tangent_unit,mul_one]

theorem realizes (p : Profile) (h : ‖E‖=1) (a b : ℝ) :
    Limits.spin (angle p E a b)=aligned p E b := by
  have u : p.T b=Limits.spin (∫ s in a..b,p.c.k s)*p.T a :=
    p.c.lowBendingCurve.tangent_eq_exp_integral_curvature a b
  rw [angle,spin_add,spin_arg (aligned_unit p h _),cumulative_sub p.curvature_cont,
    aligned,aligned,u]
  ring

theorem step (p : Profile) (E : ℂ) (a b : ℝ) :
    angle p E a (b+p.c.period)=angle p E a b+p.rotation := by
  have k := p.c.periodic_k.intervalIntegral_add_eq b 0
  rw [zero_add,←cumulative_sub p.curvature_cont] at k
  rw [angle,angle,Profile.rotation]
  linarith only [k]

end Winding

end

/-! ## The selected sign fixes the real angle sector at every interior phase -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

theorem EndData.sector (d : EndData P Y W i f v σ)
    {θ : ℕ → ℝ → ℝ} (c : ∀ n, Continuous (θ n))
    (l : ∀ n t, Limits.spin (θ n t)=tangent (P n) e (W 0) t)
    (u : ∀ᶠ n in atTop, θ n (-(ρ/2)) ∈ Ioo (-π) π) (r : s∈Ioo 0 Ray.endTime) :
    ∀ᶠ n in atTop, ∀ t∈ Icc (f n) s, θ n t-σ*π ∈ Ioo (-π) π := by
  filter_upwards [d.before,d.first,d.after r.2,d.track.hit,u] with n a b w h k t j
  apply stay_sector d.sign.sq (c n) j.1
  · apply stay_pi (c n) h.interval.1 k
    exact fun x i => by rw [l];exact a _ i
  · rwa [l]
  exact fun x i => by rw [l];exact w x ⟨i.1,i.2.trans j.2⟩

def chartLift (p : Profile) (E : ℂ) (e a t : ℝ) :=
  angle p E (head p) (clock p e t+a)

theorem chartLift_cont (p : Profile) (E : ℂ) (e a : ℝ) : Continuous (chartLift p E e a) := by
  apply (angle_cont p E (head p)).comp
  unfold clock Profile.arcAt parameter
  fun_prop

theorem head_lift (g : Vanishing P) (k : Short P Y W) :
    ∀ᶠ n in atTop, chartLift (P n) (W 0) (-1) 0 (-(ρ/2)) ∈ Ioo (-π) π := by
  filter_upwards [return_right g k,ordered g] with n h j
  rw [chartLift,add_zero,←head,angle_init]
  exact arg_in (h _ (left_mem_Icc.mpr j))

theorem tail_lift (g : Vanishing P) (k : Short P Y W) :
    ∀ᶠ n in atTop, chartLift (P n) (W 0) 1 (P n).c.period (-(ρ/2)) ∈ Ioo (-π) π := by
  filter_upwards [return_right g k,ordered g] with n h j
  rw [chartLift,←tail]
  apply stay_pi (angle_cont _ _ _) j
  · rw [angle_init];exact arg_in (h _ (left_mem_Icc.mpr j))
  intro x i
  rw [realizes _ k.peak]
  intro r
  have a := h x i
  rw [r,Complex.neg_re,Complex.one_re] at a
  exact (by norm_num : ¬ (0:ℝ)< -1) a

end Winding

end

/-! ## Exact turn from the signs of the incoming and reversed ends -/

section
namespace Winding
open Spiral Spiral.Frame
variable {P : ℕ → Profile} {Y W : ℝ → ℂ} {v : Vector4} {f y : ℕ → ℝ} {φ : ℕ → ℕ}
variable {e s t a b q r σ τ M C : ℝ} {p : Profile} {i : e^2=1} {E : ℂ}

theorem clock_center (p : Profile) (e : ℝ) : clock p e Ray.center=p.o := by
  rw [clock,parameter,center_eq,sub_self,mul_zero,Profile.arcAt,mul_zero,add_zero]

theorem lift_match (p : Profile) (h : ‖E‖=1) (z : σ^2=1) (w : τ^2=1)
    (u : chartLift p E 1 p.c.period Ray.center-σ*π ∈ Ioo (-π) π)
    (j : chartLift p E (-1) 0 Ray.center-τ*π ∈ Ioo (-π) π) :
    p.rotation=(σ-τ)*π := by
  simp only [chartLift,clock_center,add_zero] at u j
  have a := unique_angle u j (by
    rw [opposite z,opposite w,realizes p h,realizes p h,periodic p E p.o])
  rw [step] at a
  linarith only [a]

theorem turn {f' : ℕ → ℝ} {v' : Vector4} (g : Vanishing P)
    (a : EndData P Y W (e:=1) (by norm_num) f v σ)
    (b : EndData P Y W (e:=-1) (by norm_num) f' v' τ) :
    ∀ᶠ n in atTop, (P n).rotation=(σ-τ)*π := by
  have u := a.sector (fun n => chartLift_cont (P n) (W 0) 1 (P n).c.period)
    (fun n t => by rw [chartLift,realizes _ a.short.peak,periodic,aligned_at])
    (tail_lift g a.short) ⟨cpos,cend⟩
  have w := b.sector (fun n => chartLift_cont (P n) (W 0) (-1) 0)
    (fun n t => by rw [chartLift,add_zero,realizes _ b.short.peak,aligned_at])
    (head_lift g b.short) ⟨cpos,cend⟩
  filter_upwards [u,w,a.track.center.eventually_lt_const cpos,
    b.track.center.eventually_lt_const cpos] with n k l m r
  exact lift_match _ a.short.peak a.sign.sq b.sign.sq
    (k _ (right_mem_Icc.mpr m.le)) (l _ (right_mem_Icc.mpr r.le))

end Winding

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Winding.stay_pi
#print axioms ClosedSimilarity.Limits.Excess.Winding.stay_sector
#print axioms ClosedSimilarity.Limits.Excess.Winding.unique_angle
#print axioms ClosedSimilarity.Limits.Excess.Winding.realizes
#print axioms ClosedSimilarity.Limits.Excess.Winding.step
#print axioms ClosedSimilarity.Limits.Excess.Winding.EndData.sector
#print axioms ClosedSimilarity.Limits.Excess.Winding.head_lift
#print axioms ClosedSimilarity.Limits.Excess.Winding.tail_lift
#print axioms ClosedSimilarity.Limits.Excess.Winding.lift_match
#print axioms ClosedSimilarity.Limits.Excess.Winding.turn

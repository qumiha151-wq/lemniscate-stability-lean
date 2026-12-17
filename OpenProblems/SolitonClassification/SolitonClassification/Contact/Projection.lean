import SolitonClassification.Contact.Coefficients
import SolitonClassification.Contact.Identity

/-! The scale box and the oriented graph equation. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Explicit

/-- A tangent of fixed length, oriented in the direction of increasing
projection, and the rescaled similarity data. -/
structure State where
  h : ℝ
  y : ℝ
  k : ℝ
  v : ℝ
  w : ℝ
  u : ℝ
  a : ℝ
  b : ℝ

namespace State

def q (x : State) := x.b-x.k*x.u
def p (x : State) := x.a+x.k*x.w
def second (x : State) := -x.w-x.k^3/2
def third (x : State) := -x.q-3/2*x.k^2*x.v
def data (x : State) : Data := ⟨x.k,x.v,x.second,x.third,x.u,x.a⟩

structure Range (x : State) : Prop where
  h : 7/8≤x.h
  y : |x.y|≤2
  k : |x.k|≤1/6
  v : |x.v|≤1/36
  w : |x.w|≤1/216
  u : |x.u|≤1/216
  a : |x.a|≤1/1296
  b : |x.b|≤1/1296

structure Regular (x : ℝ → State) (t μ : ℝ) : Prop where
  box : (x t).Range
  cont : ContinuousAt (fun s => (x s).h) t
  dy : HasDerivAt (fun s => (x s).y) (μ*(x t).k) t
  dk : HasDerivAt (fun s => (x s).k) (μ*(x t).h⁻¹*(x t).v) t
  dv : HasDerivAt (fun s => (x s).v) (μ*(x t).h⁻¹*(x t).second) t
  dw : HasDerivAt (fun s => (x s).w) (μ*(x t).h⁻¹*(x t).q) t
  du : HasDerivAt (fun s => (x s).u) (μ*(x t).h⁻¹*(x t).p) t
  da : HasDerivAt (fun s => (x s).a) 0 t
  db : HasDerivAt (fun s => (x s).b) 0 t

variable {x : State}
open Estimate

theorem Range.positive (d : x.Range) : 0<x.h := lt_of_lt_of_le (by norm_num) d.h

theorem Range.ih (d : x.Range) : |x.h⁻¹|≤8/7 := by
  rw [abs_of_pos (inv_pos.mpr d.positive),inv_le_comm₀ d.positive (by norm_num)]
  norm_num
  linarith only [d.h]

theorem Range.second (d : x.Range) : |x.second|≤2/216 := by
  unfold State.second
  rw [div_eq_mul_inv]
  exact (bs (bn d.w) (bm (bp d.k) (bc (by norm_num)))).trans (by norm_num)

theorem Range.p (d : x.Range) : |x.p|≤2/1296 :=
  (ba d.a (bm d.k d.w)).trans (by norm_num)

theorem Range.q (d : x.Range) : |x.q|≤2/1296 :=
  (bs d.b (bm d.k d.u)).trans (by norm_num)

theorem Range.third (d : x.Range) : |x.third|≤4/1296 := by
  exact (bs (bn d.q) (bm (bm (bc (by norm_num)) (bp d.k)) d.v)).trans (by norm_num)

theorem Range.small (d : x.Range) : Small x.data := ⟨d.k,d.v,d.second,d.third,d.u,d.a⟩

end State

end Explicit

end

section

namespace Explicit

namespace State
variable {x : ℝ → State} {t μ : ℝ}

theorem Regular.second (d : Regular x t μ) :
    HasDerivAt (fun s => (x s).second) (μ*(x t).h⁻¹*(x t).third) t := by
  apply (d.dw.neg.fun_sub ((d.dk.pow 3).div_const 2)).congr_deriv
  unfold State.third
  ring

theorem Regular.evolves (d : Regular x t μ) :
    Evolves (fun s => (x s).data) t (μ*(x t).h⁻¹) := by
  refine ⟨d.dk,d.dv,d.second,?_,?_,d.da⟩
  · apply ((d.db.fun_sub (d.dk.fun_mul d.du)).neg.fun_sub
      (((d.dk.pow 2).const_mul (3/2)).fun_mul d.dv)).congr_deriv
    simp only [data,Data.jet,State.second,p,Pi.pow_apply]
    ring
  · apply d.du.congr_deriv
    simp only [data,p,State.second]
    ring

variable {z : State}
def tilt (x y : State) := (x.y+y.y)/(x.h*y.h*(x.h+y.h))
def Aligned (x y : State) := x.h^2+x.y^2=y.h^2+y.y^2
variable {y : State}

theorem Range.tilt_cap (u : z.Range) (v : y.Range) : |z.tilt y|≤3 := by
  have j := u.positive
  have k := v.positive
  have a : (7/8:ℝ)*(7/8)*(7/8+7/8)≤z.h*y.h*(z.h+y.h) := by
    gcongr <;> first | exact u.h | exact v.h
  rw [tilt,abs_div,abs_of_pos (by positivity : 0<z.h*y.h*(z.h+y.h)),
    div_le_iff₀ (by positivity)]
  linarith only [a,Estimate.ba u.y v.y]

theorem Aligned.reciprocal (e : z.Aligned y) (u : z.Range) (v : y.Range) :
    z.h⁻¹-y.h⁻¹=z.tilt y*(z.y-y.y) := by
  have j := u.positive
  have k := v.positive
  have w : z.h+y.h≠0 := (add_pos j k).ne'
  unfold tilt
  field_simp
  unfold Aligned at e
  linarith only [e]

theorem Aligned.slope (e : z.Aligned y) (u : z.Range) (v : y.Range) :
    z.y/z.h=y.y/y.h ↔ z.y=y.y := by
  have j := u.positive
  have k := v.positive
  have w : z.h+y.h≠0 := (add_pos j k).ne'
  unfold Aligned at e
  have one (l : z.h=y.h) : z.y/z.h=y.y/y.h ↔ z.y=y.y := by
    rw [←l,div_left_inj' j.ne']
  constructor
  · intro a
    have b : z.y*y.h=y.y*z.h := (div_eq_div_iff j.ne' k.ne').mp a
    have m : (z.h^2-y.h^2)*(z.h^2+z.y^2)=0 := by
      linear_combination z.h^2*e - (z.y*y.h+y.y*z.h)*b
    have l := (mul_eq_zero.mp m).resolve_right (by positivity)
    rw [sq_sub_sq] at l
    exact (one (sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left w))).mp a
  · intro a
    rw [a] at e
    have r : z.h=y.h := by nlinarith only [e,j,k]
    exact (one r).mpr a

end State

end Explicit

end

end ClosedSimilarity.ShapeMoments.Contact

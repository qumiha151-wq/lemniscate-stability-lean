import SolitonClassification.Third.Comparison

/-! # Translation, dilation and energy matching -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

def dx (p : Signature) := (p 3+p 1*p 4)/(1+(p 1)^2)
def dy (p : Signature) := (p 4-p 1*p 3)/(1+(p 1)^2)

theorem displacement (p : Signature) :
    dx p-p 1*dy p=p 3 ∧ dy p+p 1*dx p=p 4 := by
  have h : 0<1+(p 1)^2 := by positivity
  unfold dx dy
  constructor <;> field_simp <;> ring

/-- Translate the similarity center to zero and choose the units
in which the coefficient of dilation is 15/8. -/
def model (r : ℝ) (p : Signature) : HillReturn.Curve where
  x t := (route p (r*t) .x+dx p)/r
  y t := (route p (r*t) .y+dy p)/r
  A t := route p (r*t) .tx
  B t := route p (r*t) .ty
  k t := r * route p (r*t) .k
  v t := r^2 * route p (r*t) .v

theorem frame_eq (a : m.Anchored) (pos : 0<r) (t : ℝ) :
    (model r m.signature).normal t + m.rot * (model r m.signature).tangential t =
      m.across (r*t) /r := by
  have d : dx m.signature-m.rot*dy m.signature=m.vx := (displacement _).1
  have e : dy m.signature+m.rot*dx m.signature=m.vy := (displacement _).2
  simp only [HillReturn.Curve.normal,HillReturn.Curve.tangential,model,from_anchor a,
    Marked.physical,Marked.across,Marked.ax,Marked.ay,a.scale]
  field_simp
  linear_combination -m.curve.ty (r*t)*d + m.curve.tx (r*t)*e

theorem model_period (a : p∈returns) (pos : 0<r) :
    Function.Periodic (model r p).position (p 0/r) := by
  obtain ⟨m,h,rfl⟩ := realizes a.1 a.2
  intro t
  simp only [HillReturn.Curve.position,model,from_anchor h,Marked.physical,mul_add,
    mul_div_cancel₀ _ pos.ne']
  change ((m.curve.x (r*t+m.curve.period)+_)/r,(m.curve.y (r*t+m.curve.period)+_)/r)=_
  rw [m.curve.periodic_x,m.curve.periodic_y]

end ClosedSimilarity.Third

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

theorem model_profile (a : p∈returns) (pos : 0<r) (k : r^4=15/8) :
    (model r p).Profile (p 1) := by
  obtain ⟨m,h,rfl⟩ := realizes a.1 a.2
  have d (t) := (hasDerivAt_id' t).const_mul r
  constructor
  · intro t; simp only [model,from_anchor h]; exact m.curve.unit _
  · intro t; simp only [model,from_anchor h,Marked.physical]
    apply ((((m.curve.dx (r*t)).comp t (d t)).add_const _).div_const _).congr_deriv
    field_simp
  · intro t; simp only [model,from_anchor h,Marked.physical]
    apply ((((m.curve.dy (r*t)).comp t (d t)).add_const _).div_const _).congr_deriv
    field_simp
  · intro t; simp only [model,from_anchor h,Marked.physical]
    apply ((m.curve.dtx (r*t)).comp t (d t)).congr_deriv
    ring
  · intro t; simp only [model,from_anchor h,Marked.physical]
    apply ((m.curve.dty (r*t)).comp t (d t)).congr_deriv
    ring
  · intro t; simp only [model,from_anchor h,Marked.physical]
    apply (((m.curve.dk (r*t)).comp t (d t)).const_mul r).congr_deriv
    ring
  · intro t
    change HasDerivAt _ (-_ /2-15/8*(_+m.rot*_)) t
    rw [frame_eq h pos,←k]
    simp only [model,from_anchor h,Marked.physical]
    apply (((m.v_rate (r*t)).comp t (d t)).const_mul _).congr_deriv
    field_simp
    ring

theorem model_closes (a : p∈returns) (pos : 0<r) : (model r p).closes :=
  ⟨_,div_pos a.1 pos,model_period a pos⟩

end ClosedSimilarity.Third

namespace ClosedSimilarity.Third

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting ClosedSimilarity.Families
open ClosedSimilarity.Preparation
variable {p q : Signature} {m : Marked} {r : ℝ}

def rigid (r : ℝ) (p : Signature) := p 1=0 ∧ (model r p).bernoulli

theorem orbit_match (a : p∈returns) (b : q∈returns)
    (pos : 0<r) (k : r^4=15/8) (u : rigid r p) (v : rigid r q) :
    Function.Periodic (model r p).position (q 0/r) ∧
    ∃ d : ℝ,∀ t,route q t .k=route p (d+t) .k := by
  have hp := model_profile a pos k
  have hq := model_profile b pos k
  rw [u.1] at hp
  rw [v.1] at hq
  obtain ⟨s,w,h⟩ := bernoulli_match hq hp v.2 u.2
  refine ⟨(w _).mp (model_period b pos),r*s,fun t => ?_⟩
  have j := h (t/r)
  simp only [model,mul_add,mul_div_cancel₀ _ pos.ne'] at j
  exact mul_left_cancel₀ pos.ne' j

theorem action_shift (a : p∈returns) (w : q 0=p 0)
    (e : ∃ d : ℝ,∀ t,route q t .k=route p (d+t) .k) : action q=action p := by
  obtain ⟨m,h,rfl⟩ := realizes a.1 a.2
  obtain ⟨d,e⟩ := e
  have per := m.curve.periodic_k.comp (fun z => z^2)
  simp only [action,w,e,from_anchor h,Marked.physical]
  rw [intervalIntegral.integral_comp_add_left (fun t => m.curve.k t^2) d,add_zero]
  have t := per.intervalIntegral_add_eq d 0
  rw [zero_add] at t
  exact congrArg (fun v => m.curve.period*v) t

theorem action_locally_fixed (a : p∈returns) (pos : 0<r) (k : r^4=15/8)
    (u : rigid r p) :
    ∀ᶠ q in 𝓝 p,q∈returns → rigid r q → action q=action p := by
  have h := model_profile a pos k
  rw [u.1] at h
  have near := period_isolated h (model_period a pos)
  filter_upwards [((continuous_apply 0).div_const r).continuousAt.eventually near] with q j b v
  obtain ⟨l,e⟩ := orbit_match a b pos k u v
  exact action_shift a ((div_left_inj' pos.ne').mp (j l)) e

end ClosedSimilarity.Third

#print axioms ClosedSimilarity.Third.frame_eq
#print axioms ClosedSimilarity.Third.model_period
#print axioms ClosedSimilarity.Third.model_profile
#print axioms ClosedSimilarity.Third.model_closes
#print axioms ClosedSimilarity.Third.orbit_match
#print axioms ClosedSimilarity.Third.action_shift
#print axioms ClosedSimilarity.Third.action_locally_fixed

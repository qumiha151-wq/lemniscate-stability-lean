import BernoulliFlow.UpperContact

/-! # Comparison using only smooth majorants at a contact point -/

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

def Touch (f : ℝ → ℝ) (x d : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ y,f y ≤ g y) ∧ g x=f x ∧ HasDerivAt g d x

variable {f : ℝ → ℝ} {a b d x : ℝ}

theorem Touch.nonneg (p : Touch f x d) (m : IsMinOn f (Icc a b) x)
    (ax : a≤x) (xb : x<b) : 0≤d := by
  obtain ⟨g,r,e,h⟩ := p
  apply ge_of_tendsto (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))
  filter_upwards [Ioc_mem_nhdsGT xb] with y hy
  rw [slope_def_field,e]
  exact div_nonneg (sub_nonneg.mpr ((show f x≤f y from m
    (show y ∈ Icc a b from ⟨ax.trans hy.1.le,hy.2⟩)).trans (r y))) (sub_nonneg.mpr hy.1.le)

theorem Touch.minus (p : Touch f x d) (u : ℝ) :
    Touch (fun t => f t-u*t) x (d-u) := by
  obtain ⟨g,r,e,h⟩ := p
  refine ⟨fun y => g y-u*y,fun y => sub_le_sub_right (r y) _,by dsimp only;rw [e],?_⟩
  exact h.sub (hasDerivAt_const_mul u)

theorem no_rise (cf : Continuous f) (ab : a≤b)
    (p : ∀ t∈Ico a b,∃ d≤0,Touch f t d) : f b ≤ f a := by
  by_contra! inc
  have lt : a<b := lt_of_le_of_ne ab (by rintro rfl;exact (lt_irrefl _ inc))
  let u := (f b-f a)/(b-a)/2
  have pos : 0<u := by unfold u;exact half_pos (div_pos (sub_pos.mpr inc) (sub_pos.mpr lt))
  have v : u*(b-a)=(f b-f a)/2 := by unfold u;field_simp [(sub_pos.mpr lt).ne']
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab)
    (f:=fun t => f t-u*t) (by fun_prop)
  have xb : x<b := by
    apply lt_of_le_of_ne hx.2
    rintro rfl
    have r : f x-u*x ≤ f a-u*a := m (left_mem_Icc.mpr ab)
    linarith only [r,v,inc]
  obtain ⟨d,h,r⟩ := p x ⟨hx.1,xb⟩
  linarith only [(r.minus u).nonneg m hx.1 xb,h,pos]

theorem no_rise_open (cf : Continuous f) (ab : a≤b)
    (p : ∀ t∈Ioo a b,∃ d≤0,Touch f t d) : f b ≤ f a := by
  rcases eq_or_lt_of_le ab with rfl|lt
  · exact le_rfl
  apply ge_of_tendsto ((cf.tendsto a).mono_left (nhdsWithin_le_nhds (s:=Ioi a)))
  filter_upwards [Ioc_mem_nhdsGT lt] with s hs
  exact no_rise cf hs.2 (fun t ht => p t ⟨hs.1.trans_le ht.1,ht.2⟩)

end Evolution

end BernoulliFlow

#print axioms BernoulliFlow.Evolution.no_rise_open

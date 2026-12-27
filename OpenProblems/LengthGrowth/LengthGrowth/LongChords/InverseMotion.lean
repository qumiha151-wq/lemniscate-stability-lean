import LengthGrowth.LongChords.BendingLabels

/-! # Differentiation at a moving label -/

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
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

variable {F J : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
  (cj : Continuous (Function.uncurry J))
  (dx : ∀ t x,HasDerivAt (F t) (J t x) x)
include cj dx

def bridge (J : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (t s : ℝ) :=
  ∫ u in (0:ℝ)..1,J s (p t+u*(p s-p t))

theorem bridge_eq (p : ℝ → ℝ) (s t) :
    bridge J p t s*(p s-p t)=F s (p s)-F s (p t) := by
  have i : Continuous (J s) := cj.comp (continuous_const.prodMk continuous_id')
  let l (u : ℝ) := p t+u*(p s-p t)
  have e (x) : HasDerivAt l (p s-p t) x := by
    simpa only [l,one_mul] using (((hasDerivAt_id' x).mul_const (p s-p t)).const_add (p t))
  have b := intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=1)
    (fun x _ => e x) continuousOn_const i
  rw [intervalIntegral.integral_mul_const,show l 1=p s by unfold l;ring,
    show l 0=p t by simp [l],intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => dx s x) (i.intervalIntegrable _ _)] at b
  exact b

omit dx in
theorem bridge_lim (h : Continuous p) (t : ℝ) :
    Tendsto (bridge J p t) (𝓝[≠] t) (𝓝 (J t (p t))) := by
  have e : Continuous (bridge J p t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun s u => J s (p t+u*(p s-p t)))
      (cj.comp (show Continuous fun z : ℝ × ℝ => (z.1,p t+z.2*(p z.1-p t)) by fun_prop)) _ _
  have a : bridge J p t t=J t (p t) := by
    simp [bridge,intervalIntegral.integral_const]
  exact a ▸ e.continuousAt.continuousWithinAt

theorem chain (h : Continuous p)
    (k : HasDerivAt (fun r => F r (p t)) a t) (l : HasDerivAt p b t) :
    HasDerivAt (fun r => F r (p r)) (a+J t (p t)*b) t := by
  rw [hasDerivAt_iff_tendsto_slope] at k l ⊢
  apply (k.add ((bridge_lim cj h t).mul l)).congr'
  filter_upwards with s
  rw [slope_def_field,slope_def_field,slope_def_field]
  have e := bridge_eq cj dx p s t
  rw [←mul_div_assoc,e]
  ring

end Label
end Material
end Recovery

end

/-! ## Joint continuity and differentiation of the inverse material label -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

variable {F J : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
  (cj : Continuous (Function.uncurry J))
  (dx : ∀ t x,HasDerivAt (F t) (J t x) x)
include cj dx

theorem implicit (h : Continuous p) (i : ∀ s,F s (p s)=x)
    (k : HasDerivAt (fun r => F r (p t)) a t) (j : J t (p t)≠0) :
    HasDerivAt p (-a/J t (p t)) t := by
  rw [hasDerivAt_iff_tendsto_slope] at k ⊢
  have v := bridge_lim cj h t
  apply (k.neg.div v j).congr'
  filter_upwards [v.eventually (eventually_ne_nhds j)] with s l
  simp only [Pi.div_apply,slope_def_field]
  rw [div_eq_iff l]
  have e := bridge_eq cj dx p s t
  rw [i s] at e
  rw [i t,div_mul_eq_mul_div,mul_comm (p s-p t),e]
  ring

omit cj dx in
theorem inverse_joint {U : ℝ → ℝ → ℝ} (r : ∀ t,StrictMono (F t))
    (j : ∀ x,Continuous fun t => F t x) (m : ∀ t y,F t (U t y)=y) :
    Continuous (Function.uncurry U) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,x⟩
  apply tendsto_order.mpr
  constructor
  · intro y b
    have e : F s y<x := (r s b).trans_eq (m s x)
    have l : ∀ᶠ t : ℝ × ℝ in 𝓝 (s,x),F t.1 y<t.2 :=
      (isOpen_lt ((j y).comp continuous_fst) continuous_snd).mem_nhds e
    exact l.mono fun t i => (r t.1).lt_iff_lt.mp (i.trans_eq (m _ _).symm)
  · intro y b
    have e : x<F s y := (m s x).symm.trans_lt (r s b)
    have l : ∀ᶠ t : ℝ × ℝ in 𝓝 (s,x),t.2<F t.1 y :=
      (isOpen_lt continuous_snd ((j y).comp continuous_fst)).mem_nhds e
    exact l.mono fun t i => (r t.1).lt_iff_lt.mp ((m _ _).trans_lt i)

end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.bridge_lim
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.chain
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.implicit
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.inverse_joint

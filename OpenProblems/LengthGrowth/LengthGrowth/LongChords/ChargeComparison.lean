import LengthGrowth.LongChords.ChargeDissipation

/-! # Length control, cancellation of the dissipation and scalar comparison -/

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
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}
open FreeElasticScalar
variable {T R : ℝ}

def upperRecord (X : ForwardImmersion) (T R : ℝ) :=
  ∀ s,0<s → s≤T → fourthRoot s*X.energy s≤R

theorem upperRecord.pos (b : upperRecord X T R) (h : 0<T) : 0<R :=
  lt_of_lt_of_le (mul_pos (fourthRoot_pos h) (X.energy_pos h.le)) (b _ h le_rfl)

theorem upperRecord.scaled (b : upperRecord X T R) (i : 0<s) (m : s≤T) :
    X.energy s/√s≤R/fourthRoot s^3 := by
  have j := fourthRoot_pos i
  rw [←fourthRoot_sq s]
  field_simp
  linarith only [b s i m]

theorem upperRecord.length (b : upperRecord X T R) (hf : X.IsNormalFEF)
    (i : 0≤t) (m : t≤T) :
    X.length t≤X.length 0+4*R*fourthRoot t := by
  let f s := X.length s+√s*X.energy s-4*R*fourthRoot s
  have cf : ContinuousOn f (Icc 0 t) :=
    ((X.length_continuousOn.add (Real.continuous_sqrt.continuousOn.mul X.energy_continuousOn)).sub
      (continuousOn_const.mul fourthRoot_continuous.continuousOn)).mono (fun _ j => j.1)
  let v s := X.lengthRate s+X.energy s/(2*√s)-√s*X.dissipation s-R/fourthRoot s^3
  have d (s) (j : s ∈ Ioo 0 t) : HasDerivAt f (v s) s := by
    apply (((X.length_hasDerivAt_normal hf j.1).add ((Real.hasDerivAt_sqrt j.1.ne').mul
      (X.energy_hasDerivAt_normal hf j.1))).sub
        ((fourthRoot_hasDerivAt j.1).const_mul (4*R))).congr_deriv
    unfold v
    ring
  have a : AntitoneOn f (Icc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) cf (f':=v)
    · rw [interior_Icc]
      exact fun s j => (d s j).hasDerivWithinAt
    rw [interior_Icc]
    intro s j
    have y := length_rate_young _ _ _ _ (X.energy_nonneg s) (X.dissipation_nonneg s)
      (Real.sqrt_pos.mpr j.1) (X.lengthRate_sq_le j.1.le)
    unfold v
    linarith only [y,b.scaled j.1 (j.2.le.trans m),
      show X.energy s/(2*√s)=X.energy s/√s/2 by ring]
  have r := a (left_mem_Icc.mpr i) (right_mem_Icc.mpr i) i
  have e : fourthRoot 0=0 := by simp [fourthRoot]
  simp only [f,e,Real.sqrt_zero,mul_zero,zero_mul,add_zero,sub_zero] at r
  linarith only [r,mul_nonneg (Real.sqrt_nonneg t) (X.energy_nonneg t)]

end Variation

end

/-! ## Scalar comparison at the last possible crossing -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}
open FreeElasticScalar
variable {T R : ℝ}

theorem right_drop (e : f s=g s) (v : HasDerivAt f a s)
    (w : HasDerivAt g b s) (d : a<b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), f (s+h)<g (s+h) := by
  have n := ((v.sub w).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (gt_mem_nhds (sub_neg.mpr d))
  filter_upwards [n,self_mem_nhdsWithin] with h j k
  have p : 0<h := k
  simp only [Pi.sub_apply,e,sub_self,sub_zero,smul_eq_mul,inv_mul_eq_div] at j
  exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ p).mp j)

theorem contact_bound (cf : ContinuousOn f (Ici 0)) (cg : ContinuousOn g (Ici 0))
    (h : 0<T) (n : f 0<g 0)
    (d : ∀ s,0<s → s<T → f s=g s →
       ∃ A B,Upper f s A ∧ HasDerivAt g B s ∧ A<B) :
    f T≤g T := by
  have m : Icc (0:ℝ) T ⊆ Ici 0 := fun _ e => e.1
  let S := {s ∈ Icc 0 T | f s≤g s}
  have k : IsCompact S := by
    apply isCompact_Icc.of_isClosed_subset _ (fun _ e => e.1)
    exact isClosed_Icc.isClosed_le (cf.mono m) (cg.mono m)
  obtain ⟨s,⟨i,j⟩,l⟩ := k.exists_isGreatest ⟨0,⟨le_rfl,h.le⟩,n.le⟩
  rcases i.2.eq_or_lt with r|r
  · rwa [←r]
  exfalso
  have right : ∀ᶠ a in 𝓝[>] (0:ℝ), f (s+a)<g (s+a) := by
    rcases j.eq_or_lt with y|y
    · have v : 0<s := i.1.lt_of_ne (by intro w;rw [←w] at y;exact n.ne y)
      obtain ⟨A,B,⟨u,b,e,ub,du,le⟩,dg,lt⟩ := d s v r y
      filter_upwards [right_drop (e.trans y) du dg (le.trans_lt lt),self_mem_nhdsWithin] with a x p
      exact (ub _ (add_nonneg i.1 (le_of_lt (show 0<a from p)))).trans_lt x
    have a : Tendsto (fun x : ℝ => s+x) (𝓝[>] 0) (𝓝[Ici 0] s) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · have w : Tendsto (fun x : ℝ => s+x) (𝓝[>] 0) (𝓝 (s+0)) :=
          (show Continuous (fun x : ℝ => s+x) by fun_prop).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        simpa only [add_zero] using w
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact add_nonneg i.1 (le_of_lt (show 0<x from hx))
    exact a.eventually ((cf s i.1).eventually_lt (cg s i.1) y)
  obtain ⟨x,j,p,q⟩ := (right.and ((show ∀ᶠ x in 𝓝[>] (0:ℝ),0<x from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr r))))).exists
  have px : 0<x := p
  have v : s+x ∈ S := ⟨⟨add_nonneg i.1 px.le,by linarith only [show x<T-s from q]⟩,j.le⟩
  exact (lt_add_of_pos_right s px).not_ge (l v)

end Variation

end

/-! ## Cancel the dissipation term with the derivative of weighted energy -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {q d : ℝ} {Y : ClosedFrenetCurve} {P : PeriodicRegularPosition} {l : ℂ →L[ℝ] ℝ}
  {X : ForwardImmersion} {γ : ℝ → ℂ}
open FreeElasticScalar
variable {T R : ℝ}

def adjusted (X : ForwardImmersion) (l : ℂ →L[ℝ] ℝ) (q L s : ℝ) :=
  along X l q L s+400000*q*(√s*X.energy s)

theorem adjusted_cont (X : ForwardImmersion) (l : ℂ →L[ℝ] ℝ) (q : ℝ) (o : 0<L) :
    ContinuousOn (adjusted X l q L) (Ici 0) :=
  (along_cont X l q o).add
    (continuousOn_const.mul (Real.continuous_sqrt.continuousOn.mul X.energy_continuousOn))

theorem adjusted_rate (hf : X.IsNormalFEF) (m : unitTest l)
    (o : 0<L) (r : 1≤q) (i : 0<t) :
    Upper (adjusted X l q L) t
      (4*L^2*(adjusted X l q L t+X.length t)+
       q*(600000*(X.energy t/√t)+400000*(X.length t/t))) := by
  obtain ⟨v,b,e,up,der,le⟩ := first_rate hf m o r (Real.sqrt_pos.mpr i) i
  refine ⟨fun y => v y+400000*q*(√y*X.energy y),_,by simp only [adjusted,e],
    fun s n => add_le_add_left (up s n) _,der.fun_add
      (((Real.hasDerivAt_sqrt i.ne').fun_mul (X.energy_hasDerivAt_normal hf i)).const_mul
        (400000*q)),?_⟩
  rw [Real.sq_sqrt i.le] at le
  have w : 0≤q := by linarith
  have n : along X l q L t≤adjusted X l q L t :=
    le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (X.energy_nonneg _)))
  have y := mul_le_mul_of_nonneg_left n (show 0≤4*L^2 by positivity)
  rw [show 1/(2*√t)*X.energy t=X.energy t/√t/2 by ring]
  linarith only [le,y]

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.upperRecord.length
#print axioms LengthGrowth.LongChords.Variation.contact_bound
#print axioms LengthGrowth.LongChords.Variation.adjusted_rate

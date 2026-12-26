import LengthGrowth.LongChords.VariationPlateau

/-! # Flatness off contact and the discrepancy derivative -/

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

theorem Fit.neg (i : Fit p a w f u) : Fit p a w (fun x => -f x) (fun x => -u x) := by
  obtain ⟨k,h⟩ := i.lip
  have n (g v : ℝ → ℝ) {k : ℝ≥0} (d : LipschitzWith k v) :
      cost p a w (fun x => -g x) (fun x => -v x)=cost p a w g v := by
    have z : tv p (fun x => -v x)=tv p v :=
      tv_equal p d.neg d (fun c => by
        simp only [mean,diff,neg_sub_neg,abs_sub_comm (v _) (v (_+c))])
    simp only [cost,penalty,z,neg_sub_neg,show ∀ x,(g x-v x)^2=(v x-g x)^2 from fun x => by ring]
  refine ⟨⟨k,h.neg⟩,fun x => by simp only [i.per x],?_⟩
  intro j v d z
  rw [n f u h,←show cost p a w f (fun x => -v x)=cost p a w (fun x => -f x) v by
    simpa only [neg_neg] using n (fun x => -f x) v d]
  exact i.best _ d.neg (fun x => by simp only [z x])

structure Problem (p a : ℝ) (w f : ℝ → ℝ) : Prop where
  period : 0<p
  coeff : 0≤a
  cw : Continuous w
  pw : Function.Periodic w p
  cf : Continuous f
  pf : Function.Periodic f p
  pos : ∀ s, 0<w s

theorem Fit.flat_up (i : Fit p a w f u) (b : Problem p a w f)
    (z : f x<u x) : u =ᶠ[𝓝 x] (fun _ => u x) := by
  obtain ⟨k,d⟩ := i.lip
  obtain ⟨m,r,t⟩ := exists_between z
  have j := (b.cf.continuousAt.eventually (gt_mem_nhds r)).and
    (d.continuous.continuousAt.eventually (lt_mem_nhds t))
  obtain ⟨δ,δp,g⟩ := Metric.eventually_nhds_iff.mp j
  let h := min δ p/5
  have e := b.period
  have hp : 0<h := by unfold h;positivity
  have h1 : 3*h<δ := by unfold h;linarith only [min_le_left δ p,δp]
  have h2 : 2*h≤p/2 := by unfold h;linarith only [min_le_right δ p,e]
  have q (s t) (l : |s-x|<h) (n : |t-s|≤h) : u t≤u s := by
    apply i.lower_target e b.coeff b.cw b.pw b.cf b.pf b.pos hp h2 _ n
    intro y v
    have a : dist y x<δ := by
      rw [Real.dist_eq]
      linarith only [abs_sub_le y s x,l,v,h1]
    exact (g a).1.le.trans (g (show dist s x<δ by rw [Real.dist_eq];linarith)).2.le
  filter_upwards [Metric.ball_mem_nhds x hp] with y hy
  rw [Metric.mem_ball,Real.dist_eq] at hy
  exact le_antisymm (q x y (by simpa using hp) hy.le)
    (q y x hy (by rw [abs_sub_comm];exact hy.le))

theorem Fit.flat (i : Fit p a w f u) (b : Problem p a w f)
    (z : u x≠f x) : u =ᶠ[𝓝 x] (fun _ => u x) := by
  rcases lt_or_gt_of_ne z with h|h
  · have z := i.neg.flat_up ⟨b.period,b.coeff,b.cw,b.pw,b.cf.neg,
      fun y => by simp only [b.pf y],b.pos⟩ (neg_lt_neg h)
    filter_upwards [z] with t ht
    exact neg_injective ht
  exact i.flat_up b h
end Variation

end

/-! ## The fitted discrepancy is no less regular than the projected position -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

def Free (z f : ℝ → ℝ) : Prop :=
  ∀ s,z s≠0 → (fun x => z x+f x) =ᶠ[𝓝 s] (fun _ => z s+f s)

theorem Fit.free (i : Fit p a w f u) (b : Problem p a w f) : Free (fun s => u s-f s) f := by
  intro s h
  simpa only [sub_add_cancel] using i.flat b (sub_ne_zero.mp h)

variable {z : ℝ → ℝ}
theorem Free.no_hit (b : Free z f) (d : Continuous z) (l : LipschitzWith k f) (i : x≤y)
    (n : ∀ s∈Ioo x y,z s ≠ 0) : |z x-z y| ≤ (k:ℝ)*(y-x) := by
  rcases i.eq_or_lt with e|e
  · simp [e]
  obtain ⟨s,_,h⟩ := exists_hasDerivAt_eq_slope (fun s => z s+f s) (fun _ => 0) e
    (d.add l.continuous).continuousOn
    (fun s hs => (hasDerivAt_const s _).congr_of_eventuallyEq (b s (n s hs)))
  have g := (div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr e.ne')
  have a := l.dist_le_mul y x
  rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr e)] at a
  rw [show z x-z y=f y-f x by linarith only [g]]
  exact a

theorem Free.bound (b : Free z f) (d : Continuous z) (l : LipschitzWith k f) (i : x≤y) :
    |z x-z y| ≤ (k:ℝ)*(y-x) := by
  let S := Icc x y ∩ {s | z s=0}
  have h : IsCompact S := isCompact_Icc.inter_right (isClosed_eq d continuous_const)
  by_cases c : S.Nonempty
  · obtain ⟨u,⟨⟨p,q⟩,hu⟩,m⟩ := h.exists_isLeast c
    obtain ⟨v,⟨⟨l₁,l₂⟩,hv⟩,n⟩ := h.exists_isGreatest c
    have a := b.no_hit d l p (fun s j w => j.2.not_ge (m ⟨⟨j.1.le,j.2.le.trans q⟩,w⟩))
    have e := b.no_hit d l l₂ (fun s j w => j.1.not_ge (n ⟨⟨l₁.trans j.1.le,j.2.le⟩,w⟩))
    change z u=0 at hu
    change z v=0 at hv
    rw [hu] at a
    rw [hv] at e
    linarith only [abs_sub_le (z x) 0 (z y),a,e,mul_le_mul_of_nonneg_left
      (show u≤v from m ⟨⟨l₁,l₂⟩,hv⟩) k.coe_nonneg]
  exact b.no_hit d l i (fun s j w => c ⟨s,Ioo_subset_Icc_self j,w⟩)

theorem Free.lip (b : Free z f) (d : Continuous z) (l : LipschitzWith k f) : LipschitzWith k z := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total x y with g|g
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr g)]
    exact b.bound d l g
  rw [abs_sub_comm (z x),abs_of_nonneg (sub_nonneg.mpr g)]
  exact b.bound d l g

theorem Free.square (b : Free z f) (d : Continuous z) (l : LipschitzWith k f)
    (h : HasDerivAt f a x) : HasDerivAt (fun y => z y^2) (-2*z x*a) x := by
  by_cases u : z x=0
  · rw [u,mul_zero,zero_mul]
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g:=fun y : ℝ => (k:ℝ)^2*|y|)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have v : 0 < |y| := abs_pos.mpr hy
      have j := (b.lip d l).dist_le_mul (x+y) x
      rw [Real.dist_eq,Real.dist_eq,u,sub_zero,add_sub_cancel_left] at j
      rw [Real.dist_eq,sub_zero,u,zero_pow (by decide : 2≠0),sub_zero,smul_eq_mul,
        inv_mul_eq_div,abs_div,div_le_iff₀ v,abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) j 2).trans_eq (by ring)
    simpa using (show Continuous (fun y : ℝ => (k:ℝ)^2*|y|) by fun_prop).tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have m : HasDerivAt z (-a) x := by
    apply (h.const_sub (z x+f x)).congr_of_eventuallyEq
    filter_upwards [b x u] with y hy
    exact eq_sub_of_add_eq hy
  apply (m.fun_pow 2).congr_deriv
  norm_num
end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.Fit.flat
#print axioms LengthGrowth.LongChords.Variation.Free.lip
#print axioms LengthGrowth.LongChords.Variation.Free.square

import LengthGrowth.LongChords.FitExistence

/-! # Compressing an arc by a periodic plateau -/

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

theorem times_lip (d : LipschitzWith k f) (a : ℝ) :
    LipschitzWith (⟨|a|,abs_nonneg a⟩*k) (fun x => a*f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have z := d.dist_le_mul x y
  simp only [Real.dist_eq] at z ⊢
  rw [←mul_sub,abs_mul,NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left z (abs_nonneg _)

theorem tv_times (d : LipschitzWith k f) (a p : ℝ) : tv p (fun x => a*f x) = |a| * tv p f := by
  have h := (mean_limit p d).const_mul |a|
  apply tendsto_nhds_unique (mean_limit p (times_lip d a))
  apply h.congr'
  filter_upwards with u
  simp only [mean,diff,←mul_sub,abs_mul,mul_div_assoc,intervalIntegral.integral_const_mul]

theorem tv_plus (q : 0≤p) (d : LipschitzWith k f) (e : LipschitzWith j g) :
    tv p (fun x => f x+g x)≤tv p f+tv p g := by
  apply le_of_tendsto_of_tendsto (mean_limit _ (d.add e)) ((mean_limit _ d).add (mean_limit _ e))
  filter_upwards [self_mem_nhdsWithin] with h hv
  change mean p h _≤mean p h f+mean p h g
  unfold mean
  rw [←intervalIntegral.integral_add ((cont d.continuous h).intervalIntegrable _ _)
    ((cont e.continuous h).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on q ((cont (d.add e).continuous _).intervalIntegrable _ _)
    (((cont d.continuous h).add (cont e.continuous h)).intervalIntegrable _ _)
  intro x _
  change _≤diff f h x+diff g h x
  unfold diff
  simp only [←add_div,add_sub_add_comm]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (le_of_lt hv)

theorem tv_translate (d : LipschitzWith k f) (a p : ℝ) : tv p (fun x => f x+a) = tv p f :=
  tv_equal _ (raise_lip d a) d (fun c => by simp only [mean,diff,add_sub_add_right_eq_sub])

theorem tv_lap (z : Function.Periodic f p) (a : ℝ) :
    (∫ x in a..a+p,|deriv f x|)=tv p f := by
  simpa only [Function.comp_apply,zero_add,tv] using
    (((shifted z).comp abs).intervalIntegral_add_eq a 0)

theorem oscillation (d : LipschitzWith k f) (z : Function.Periodic f p) (e : 0<p) (x y : ℝ) :
    2*|f x-f y|≤tv p f := by
  obtain ⟨a,s,h⟩ := z.exists_mem_Ico e x y
  have i := endpoint d s.1
  have j := endpoint d s.2.le
  rw [z y,abs_sub_comm] at j
  rw [h,←tv_lap z y,←intervalIntegral.integral_add_adjacent_intervals
    (finite d y a) (finite d a (y+p))]
  linarith only [i,j]
end Variation

end

/-! ## A periodic plateau with exactly two units of variation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem monotone_tv (d : LipschitzWith k f) (h : a≤b) (m : MonotoneOn f (Icc a b)) :
    (∫ s in a..b,|deriv f s|)=f b-f a := by
  rw [←displacement d]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le h]
  intro s hs
  exact abs_of_nonneg (by rw [←derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)];exact m.derivWithin_nonneg)

theorem antitone_tv (d : LipschitzWith k f) (h : a≤b) (m : AntitoneOn f (Icc a b)) :
    (∫ s in a..b,|deriv f s|)=f a-f b := by
  rw [←neg_sub (f b),←displacement d,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le h]
  intro s hs
  exact abs_of_nonpos (by rw [←derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)];exact m.derivWithin_nonpos)

def valley (p x r h t : ℝ) :=
  min (max (‖((t-x:ℝ):AddCircle p)‖-r) 0) h

theorem valley_lip (q : 0<p) (x r h : ℝ) : LipschitzWith 1 (valley p x r h) := by
  have i : LipschitzWith 1 (fun t : ℝ => ‖((t-x:ℝ):AddCircle p)‖-r) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,sub_sub_sub_cancel_right]
    apply (abs_norm_sub_norm_le _ _).trans
    rw [←AddCircle.coe_sub,sub_sub_sub_cancel_right]
    rcases le_total |u-v| (|p|/2) with e|e
    · exact ((AddCircle.norm_coe_eq_abs_iff p q.ne').mpr e).le
    exact (AddCircle.norm_le_half_period p q.ne').trans e
  exact (i.max_const 0).min_const h

theorem valley_per (p x r h : ℝ) : Function.Periodic (valley p x r h) p := by
  intro s
  rw [valley,valley,add_sub_right_comm,AddCircle.coe_add_period]

theorem valley_at (q : 0<p) (r h : ℝ) (i : |s-x|≤p/2) :
    valley p x r h s=min (max (|s-x|-r) 0) h := by
  rw [valley,(AddCircle.norm_coe_eq_abs_iff p q.ne').mpr (by rwa [abs_of_pos q])]

theorem valley_tv (q : 0<p) (l : 0≤r) (n : 0≤h) (b : r+h≤p/2) (x : ℝ) :
    tv p (valley p x r h)=2*h := by
  have i := valley_lip q x r h
  have L : AntitoneOn (valley p x r h) (Icc (x-p/2) x) := by
    intro u y v z e
    have eq (s) (d : s∈Icc (x-p/2) x) : |s-x|=x-s :=
      abs_sub_comm _ _ |>.trans (abs_of_nonneg (sub_nonneg.mpr d.2))
    rw [valley_at q _ _ (by rw [eq v z];linarith only [z.1]),
      valley_at q _ _ (by rw [eq u y];linarith only [y.1]),eq u y,eq v z]
    gcongr
  have R : MonotoneOn (valley p x r h) (Icc x (x+p/2)) := by
    intro u y v z e
    have eq (s) (d : s∈Icc x (x+p/2)) : |s-x|=s-x :=
      abs_of_nonneg (sub_nonneg.mpr d.1)
    rw [valley_at q _ _ (by rw [eq u y];linarith only [y.2]),
      valley_at q _ _ (by rw [eq v z];linarith only [z.2]),eq u y,eq v z]
    gcongr
  rw [←tv_lap (valley_per p x r h) (x-p/2),show x-p/2+p=x+p/2 by ring,
    ←intervalIntegral.integral_add_adjacent_intervals (finite i _ x) (finite i x _),
    antitone_tv i (by linarith) L,monotone_tv i (by linarith) R]
  have end1 : |x-p/2-x|=p/2 := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
  have end2 : |x+p/2-x|=p/2 := by rw [add_sub_cancel_left,abs_of_pos (by positivity)]
  have lo : |x-x|≤p/2 := by rw [sub_self,abs_zero];positivity
  rw [valley_at q _ _ end1.le,valley_at q _ _ end2.le,valley_at q _ _ lo,
    end1,end2,sub_self,abs_zero,zero_sub,max_eq_right (neg_nonpos.mpr l),min_eq_left n,
    min_eq_right (le_max_of_le_left (by linarith only [b] : h≤p/2-r))]
  ring
end Variation

end

/-! ## A plateau competitor forces a scalar upper bound on a free arc -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem Fit.cap (i : Fit p a w f u) (q : 0<p) (r : 0≤a)
    (cw : Continuous w) (pw : Function.Periodic w p) (cf : Continuous f)
    (pf : Function.Periodic f p) (l : ∀ s,0<w s)
    (d : LipschitzWith k v) (pv : Function.Periodic v p)
    (x y : ℝ) (m : u x≤v x) (n : tv p v≤2*(v y-v x))
    (test : ∀ s, v s<u s → f s≤v s) : ∀ s,u s≤v s := by
  obtain ⟨j,h⟩ := i.lip
  let lo s := min (u s) (v s)
  let hi s := max (u s) (v s)
  have pl : Function.Periodic lo p := fun s => by simp only [lo,i.per s,pv s]
  have ph : Function.Periodic hi p := fun s => by simp only [hi,i.per s,pv s]
  have b : tv p v ≤ tv p hi := by
    have g := oscillation (h.max d) ph q y x
    have z : hi x=v x := max_eq_right m
    change 2*|hi y-hi x|≤_ at g
    linarith only [g,n,z,le_abs_self (hi y-hi x),show v y≤hi y from le_max_right _ _]
  have t : tv p lo≤tv p u := by
    have j : tv p lo+tv p hi≤tv p u+tv p v := lattice q.le h d
    linarith only [j,b]
  have y := i.best lo (h.min d) pl
  unfold cost at y
  have z : penalty p w f u≤penalty p w f lo := by
    linarith only [y,mul_le_mul_of_nonneg_left t r]
  let F s := w s*(u s-f s)^2
  let G s := w s*(lo s-f s)^2
  have v₁ : Function.Periodic F p :=
    fun s => by simp only [F,pw s,pf s,i.per s]
  have v₂ : Function.Periodic G p :=
    fun s => by simp only [G,pw s,pf s,pl s]
  have hit (s) (o : v s<u s) : G s < F s := by
    unfold G F lo
    rw [min_eq_right o.le]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (sub_lt_sub_right o _)
      (sub_nonneg.mpr (test s o)) (by decide : 2≠0)) (l s)
  have le (s) : G s≤F s := by
    rcases lt_or_ge (v s) (u s) with x|x
    · exact (hit s x).le
    simp only [G,F,lo,min_eq_left x,le_refl]
  intro s
  by_contra! o
  exact (hit s o).ne' (ordered q (residual cw cf h.continuous)
    (residual cw cf (h.min d).continuous) v₁ v₂ le z s)

theorem Fit.lower_target (i : Fit p a w f u) (q : 0<p) (r : 0≤a)
    (cw : Continuous w) (pw : Function.Periodic w p) (cf : Continuous f)
    (pf : Function.Periodic f p) (l : ∀ s,0<w s)
    (j : 0<h) (b : 2*h≤p/2)
    (test : ∀ s,|s-x|≤2*h → f s≤u x)
    (z : |y-x|≤h) : u y≤u x := by
  obtain ⟨k,d⟩ := i.lip
  let A := tv p u/h
  have ap : 0≤A := div_nonneg (tv_pos q.le _) j.le
  let v s := A*valley p x h h s+u x
  have pv : Function.Periodic v p := fun s => by simp only [v,valley_per p x h h s]
  have dv := raise_lip (times_lip (valley_lip q x h h) A) (u x)
  have w0 (s) (e : |s-x|≤h) : v s=u x := by
    unfold v
    rw [valley_at q _ _ (by linarith),max_eq_right (sub_nonpos.mpr e),min_eq_left j.le,
      mul_zero,zero_add]
  have m := w0 x (by rw [sub_self,abs_zero];exact j.le)
  have n : tv p v≤2*(v (x+p/2)-v x) := by
    have y : |x+p/2-x|=p/2 := by rw [add_sub_cancel_left,abs_of_pos (by positivity)]
    rw [m,show v (x+p/2)=A*h+u x by
      unfold v;rw [valley_at q _ _ y.le,y,max_eq_left (by linarith),min_eq_right (by linarith)]]
    unfold v
    rw [tv_translate (times_lip (valley_lip q x h h) A),tv_times (valley_lip q x h h),
      valley_tv q j.le j.le (by linarith),abs_of_nonneg ap]
    exact le_of_eq (by ring)
  have o (s) (e : v s<u s) : f s≤v s := by
    let P t := (u t,v t,f t)
    have per : Function.Periodic P p :=
      fun s => by simp only [P,i.per s,pv s,pf s]
    obtain ⟨t,g,z⟩ := per.exists_mem_Ico q s (x-p/2)
    have j₁ : |t-x|≤p/2 := abs_le.mpr ⟨by linarith only [g.1],by linarith only [g.2]⟩
    simp only [P,Prod.mk.injEq] at z
    rw [z.1,z.2.1] at e
    rw [z.2.2,z.2.1]
    rcases le_or_gt |t-x| (2*h) with w|w
    · apply (test t w).trans
      unfold v valley
      exact le_add_of_nonneg_left (mul_nonneg ap (le_min (le_max_right _ _) j.le))
    exfalso
    unfold v at e
    rw [valley_at q _ _ j₁,max_eq_left (by linarith),min_eq_right (by linarith),
      show A*h=tv p u from div_mul_cancel₀ _ j.ne'] at e
    linarith only [e,oscillation d i.per q t x,le_abs_self (u t-u x),tv_pos q.le u]
  exact (i.cap q r cw pw cf pf l dv pv x (x+p/2) m.ge n o y).trans_eq (w0 y z)
end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.tv_plus
#print axioms LengthGrowth.LongChords.Variation.oscillation
#print axioms LengthGrowth.LongChords.Variation.valley_tv
#print axioms LengthGrowth.LongChords.Variation.Fit.lower_target

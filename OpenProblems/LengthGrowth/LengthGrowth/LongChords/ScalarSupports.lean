import LengthGrowth.LongChords.ArcStress
import LengthGrowth.ActualFlow.BendingCutoffFlux

/-! # Upper and lower supports for the scalar minimum along a family -/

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

theorem Fit.scale (i : Fit p a w f u) (b : Problem p a w f) :
    a*tv p u+2*(∫ x in 0..p,charge w f u x*u x)=0 := by
  obtain ⟨k,d⟩ := i.lip
  have low := i.first b d i.per
  have side := neg_le_abs (∫ x in 0..p,charge w f u x*u x)
  refine le_antisymm ?_ (by linarith only [low,side])
  let B := ∫ x in 0..p,w x*u x^2
  have h : Tendsto (fun t : ℝ => t*B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).mul_const B
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t d₁ d₂
  have v : 0<t := d₁
  have n : t<1 := d₂
  have per : Function.Periodic (fun x => (1-t)*u x) p := fun x => by simp only [i.per x]
  have m := i.best _ (times_lip d _) per
  have c₁ := residual b.cw b.cf d.continuous
  have c₂ : Continuous (fun x => 2*t*(charge w f u x*u x)) :=
    ((i.cq b).mul d.continuous).const_mul _
  have c₃ : Continuous (fun x => t^2*(w x*u x^2)) :=
    (b.cw.mul (d.continuous.pow 2)).const_mul _
  have e : penalty p w f (fun x => (1-t)*u x)=penalty p w f u-
      2*t*(∫ x in 0..p,charge w f u x*u x)+t^2*B := by
    unfold penalty B
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
      ←intervalIntegral.integral_add ((c₁.intervalIntegrable _ _).sub (c₂.intervalIntegrable _ _))
        (c₃.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [charge]
    ring
  unfold cost at m
  rw [tv_times d,abs_of_pos (sub_pos.mpr n),e] at m
  apply le_of_mul_le_mul_left _ v
  linarith only [m]

def dual (p : ℝ) (z w f : ℝ → ℝ) :=
  ∫ x in 0..p,(-2*(z x*f x)-z x^2/w x)

theorem Fit.dual_eq (i : Fit p a w f u) (b : Problem p a w f) :
    dual p (charge w f u) w f=cost p a w f u := by
  obtain ⟨k,d⟩ := i.lip
  have e := i.scale b
  have z : a*tv p u= -2*(∫ x in 0..p,charge w f u x*u x) := by linarith only [e]
  have c : Continuous (fun x => -2*(charge w f u x*u x)) :=
    ((i.cq b).mul d.continuous).const_mul _
  rw [dual,cost,z,penalty,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (c.intervalIntegrable _ _)
      ((residual b.cw b.cf d.continuous).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [charge]
  field_simp [(b.pos x).ne']
  ring

theorem Fit.dual_le {W : ℝ → ℝ} (i : Fit p a w f u) (b : Problem p a w f)
    (e : Problem p a W g) (l : LipschitzWith k v) (pv : Function.Periodic v p) :
    dual p (charge w f u) W g≤cost p a W g v := by
  let z := charge w f u
  have j := i.first b l pv
  have t : -2*(∫ x in 0..p,z x*v x)≤a*tv p v := by
    linarith only [j,neg_le_abs (∫ x in 0..p,z x*v x)]
  apply le_trans _ (add_le_add_left t (penalty p W g v))
  have c : Continuous (fun x => -2*(z x*v x)) := ((i.cq b).mul l.continuous).const_mul _
  have r : Continuous (fun x => -2*(z x*g x)-z x^2/W x) :=
    (((i.cq b).mul e.cf).const_mul _).sub (((i.cq b).pow 2).div e.cw (fun x => (e.pos x).ne'))
  rw [dual,penalty,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (c.intervalIntegrable _ _)
      ((residual e.cw e.cf l.continuous).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on b.period.le (r.intervalIntegrable _ _)
    ((c.add (residual e.cw e.cf l.continuous)).intervalIntegrable _ _)
  intro x _
  change -2*(z x*g x)-z x^2/W x≤ -2*(z x*v x)+W x*(v x-g x)^2
  have s := e.pos x
  field_simp
  linarith only [sq_nonneg (z x-W x*(v x-g x))]

end Variation

end

/-! ## Selecting minimizers and bounding the two contributions -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

def selected (p a : ℝ) (w f : ℝ → ℝ) : ℝ → ℝ :=
  Classical.epsilon (Fit p a w f)

def value (p a : ℝ) (w f : ℝ → ℝ) := cost p a w f (selected p a w f)

theorem exists_fit (b : Problem p a w f) (dw : LipschitzWith j w)
    (df : LipschitzWith k f) : Fit p a w f (selected p a w f) :=
  Classical.epsilon_spec (fit_periodic b.period b.coeff dw df b.pw b.pf b.pos)

theorem Fit.top (i : Fit p a w f u) (b : Problem p a w f) (df : LipschitzWith k f) :
    cost p a w f u≤a*tv p f := by
  simpa only [cost,penalty,sub_self,sq,zero_mul,mul_zero,intervalIntegral.integral_zero,
    add_zero] using i.best f df b.pf

theorem below (b : Problem p a w f) (u : ℝ → ℝ) :
    0≤penalty p w f u ∧ penalty p w f u≤cost p a w f u ∧ a*tv p u≤cost p a w f u := by
  have m : 0≤penalty p w f u := intervalIntegral.integral_nonneg b.period.le
    (fun x _ => mul_nonneg (b.pos x).le (sq_nonneg _))
  exact ⟨m,le_add_of_nonneg_left (mul_nonneg b.coeff (tv_pos b.period.le _)),
    le_add_of_nonneg_right m⟩

end Variation

end

/-! ## Continuity of the minimum from matching upper and lower supports -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem value_continuous {W F : ℝ → ℝ → ℝ}
    (cw : ContinuousOn (fun z : ℝ×ℝ => W z.1 z.2) (Ici 0 ×ˢ univ))
    (cf : ContinuousOn (fun z : ℝ×ℝ => F z.1 z.2) (Ici 0 ×ˢ univ))
    (b : ∀ t,0≤t → Problem p a (W t) (F t))
    (i : ∀ t,0≤t → Fit p a (W t) (F t) (selected p a (W t) (F t))) :
    ContinuousOn (fun t => value p a (W t) (F t)) (Ici 0) := by
  intro t ht
  let u := selected p a (W t) (F t)
  let z := charge (W t) (F t) u
  obtain ⟨k,d⟩ := (i t ht).lip
  have sub : (Ici (0:ℝ) ×ˢ uIcc (0:ℝ) p) ⊆ Ici (0:ℝ) ×ˢ (univ : Set ℝ) :=
    fun _ o => ⟨o.1,mem_univ _⟩
  have uc : ContinuousOn (fun x : ℝ×ℝ => u x.2) (Ici 0 ×ˢ uIcc 0 p) :=
    (d.continuous.comp continuous_snd).continuousOn
  have zc : ContinuousOn (fun x : ℝ×ℝ => z x.2) (Ici 0 ×ˢ uIcc 0 p) :=
    (((i t ht).cq (b t ht)).comp continuous_snd).continuousOn
  have lp : ContinuousOn (fun s => dual p z (W s) (F s)) (Ici 0) := by
    apply continuousOn_intervalIntegral_forward (F:=fun s x => -2*(z x*F s x)-z x^2/W s x)
    exact (continuousOn_const.mul (zc.mul (cf.mono sub))).sub
      ((zc.pow 2).div (cw.mono sub) (fun x j => ((b x.1 j.1).pos x.2).ne'))
  have up : ContinuousOn (fun s => cost p a (W s) (F s) u) (Ici 0) := by
    apply continuousOn_const.add
    apply continuousOn_intervalIntegral_forward (F:=fun s x => W s x*(u x-F s x)^2)
    exact (cw.mono sub).mul ((uc.sub (cf.mono sub)).pow 2)
  have e : Tendsto (fun s => dual p z (W s) (F s)) (𝓝[Ici 0] t) (𝓝 (value p a (W t) (F t))) := by
    rw [value,←(i t ht).dual_eq (b t ht)]
    exact lp t ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' e (up t ht)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨j,l⟩ := (i s hs).lip
    exact (i t ht).dual_le (b t ht) (b s hs) l (i s hs).per
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (i s hs).best u d (i t ht).per

end Variation

end

/-! ## Differentiation in time for a fixed continuous competitor -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem smooth_time_cont {I : Set ℝ} {F : ℝ → ℝ → ℝ} (hI : IsOpen I)
    (h : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ => F z.1 z.2) (I ×ˢ univ)) :
    ContinuousOn (fun z : ℝ×ℝ => deriv (fun t => F t z.2) z.1) (I ×ˢ univ) := by
  let D := fun x u => fderiv ℝ (fun z : ℝ×ℝ => F z.1 z.2) (x,u) (1,0)
  have c : ContinuousOn (fun z : ℝ×ℝ => D z.1 z.2) (I ×ˢ univ) :=
    (h.continuousOn_fderiv_of_isOpen (hI.prod isOpen_univ) (by simp)).clm_apply continuousOn_const
  apply c.congr
  rintro ⟨x,u⟩ hx
  have d : DifferentiableAt ℝ (fun z : ℝ×ℝ => F z.1 z.2) (x,u) :=
    (h.differentiableOn (by simp) (x,u) hx).differentiableAt
      ((hI.prod isOpen_univ).mem_nhds hx)
  have p : HasDerivAt (fun y : ℝ => (y,u)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x u)
  exact (d.hasFDerivAt.comp_hasDerivAt x p).deriv

theorem cost_derivative {I : Set ℝ} {W F : ℝ → ℝ → ℝ} (hI : IsOpen I)
    (cw : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ => W z.1 z.2) (I ×ˢ univ))
    (cf : ContDiffOn ℝ ∞ (fun z : ℝ×ℝ => F z.1 z.2) (I ×ˢ univ))
    (cu : Continuous u) (ht : t ∈ I) (a p : ℝ) :
    HasDerivAt (fun s => cost p a (W s) (F s) u)
      (∫ x in 0..p, deriv (fun s => W s x) t*(u x-F t x)^2+
        W t x*(2*(u x-F t x)*(-deriv (fun s => F s x) t))) t := by
  apply HasDerivAt.const_add
  let D y x := deriv (fun s => W s x) y*(u x-F y x)^2+
    W y x*(2*(u x-F y x)*(-deriv (fun s => F s x) y))
  have z : ContinuousOn (fun z : ℝ×ℝ => u z.2-F z.1 z.2) (I ×ˢ univ) :=
    (cu.comp continuous_snd).continuousOn.sub cf.continuousOn
  have e : ContinuousOn (fun x : ℝ×ℝ => D x.1 x.2) (I ×ˢ univ) :=
    ((smooth_time_cont hI cw).mul (z.pow 2)).add
      (cw.continuousOn.mul ((continuousOn_const.mul z).mul (smooth_time_cont hI cf).neg))
  have sub : (I ×ˢ uIcc (0:ℝ) p) ⊆ I ×ˢ (univ : Set ℝ) := fun _ o => ⟨o.1,mem_univ _⟩
  apply hasDerivAt_intervalIntegral_of_continuousOn (F:=fun y x => W y x*(u x-F y x)^2)
    (D:=D) hI ((cw.continuousOn.mul (z.pow 2)).mono sub) (e.mono sub) _ ht
  intro y hy x _
  have w := joint_smooth_time_hasDerivAt hI (f:=W) cw hy x
  have d := joint_smooth_time_hasDerivAt hI (f:=F) cf hy x
  apply (w.fun_mul ((d.const_sub (u x)).fun_pow 2)).congr_deriv
  simp only [D,Nat.cast_ofNat,Nat.reduceSub,pow_one]

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.Fit.dual_eq
#print axioms LengthGrowth.LongChords.Variation.Fit.dual_le
#print axioms LengthGrowth.LongChords.Variation.exists_fit
#print axioms LengthGrowth.LongChords.Variation.value_continuous
#print axioms LengthGrowth.LongChords.Variation.cost_derivative

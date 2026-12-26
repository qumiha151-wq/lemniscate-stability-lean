import LengthGrowth.LongChords.ArcVariationBox

/-! # Global periodic minimizers by a Lipschitz comparison principle -/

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

theorem lattice_four (x y u v : ℝ) :
    |min x y-min u v|+|max x y-max u v| ≤ |x-u|+|y-v| := by
  rcases le_total x y with i|i <;> rcases le_total u v with l|l
  · rw [min_eq_left i,min_eq_left l,max_eq_right i,max_eq_right l]
  · rw [min_eq_left i,min_eq_right l,max_eq_right i,max_eq_left l]
    simp only [abs_eq_max_neg,max_def]
    split_ifs <;> linarith
  · rw [min_eq_right i,min_eq_left l,max_eq_left i,max_eq_right l]
    simp only [abs_eq_max_neg,max_def]
    split_ifs <;> linarith
  rw [min_eq_right i,min_eq_right l,max_eq_left i,max_eq_left l,add_comm]

theorem lattice (q : 0≤p) (d : LipschitzWith k f) (e : LipschitzWith j g) :
    tv p (fun x => min (f x) (g x))+tv p (fun x => max (f x) (g x)) ≤ tv p f+tv p g := by
  apply le_of_tendsto_of_tendsto ((mean_limit _ (d.min e)).add (mean_limit _ (d.max e)))
    ((mean_limit _ d).add (mean_limit _ e))
  filter_upwards [self_mem_nhdsWithin] with h v
  have i : 0<h := v
  show mean p h _+mean p h _≤mean p h f+mean p h g
  unfold mean
  rw [←intervalIntegral.integral_add ((cont (d.min e).continuous h).intervalIntegrable _ _)
    ((cont (d.max e).continuous h).intervalIntegrable _ _),
    ←intervalIntegral.integral_add ((cont d.continuous h).intervalIntegrable _ _)
    ((cont e.continuous h).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on q
    (((cont (d.min e).continuous h).add (cont (d.max e).continuous h)).intervalIntegrable _ _)
    (((cont d.continuous h).add (cont e.continuous h)).intervalIntegrable _ _)
  intro s _
  change diff _ _ _+diff _ _ _≤diff f h s+diff g h s
  unfold diff
  rw [←add_div,←add_div]
  exact div_le_div_of_nonneg_right (lattice_four _ _ _ _) i.le

theorem contract (q : 0≤p) (d : LipschitzWith k f) (e : LipschitzWith j g)
    (u : ∀ x y,|f x-f y|≤|g x-g y|) : tv p f≤tv p g := by
  apply le_of_tendsto_of_tendsto (mean_limit _ d) (mean_limit _ e)
  filter_upwards [self_mem_nhdsWithin] with h v
  exact intervalIntegral.integral_mono_on q ((cont d.continuous h).intervalIntegrable _ _)
    ((cont e.continuous h).intervalIntegrable _ _)
    (fun s _ => div_le_div_of_nonneg_right (u (s+h) s) (le_of_lt v))
end Variation

end

/-! ## Clamped compact minimizers minimize against all profiles with the same Lipschitz bound -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

def clip (M x : ℝ) := min (max x (-M)) M
theorem clip_in (h : 0≤M) (x) : |clip M x|≤M :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (neg_le_self h),min_le_right _ _⟩
theorem clip_fix (h : |x|≤M) : clip M x=x := by
  rw [clip,max_eq_left (abs_le.mp h).1,min_eq_left (abs_le.mp h).2]

theorem clip_contract (M x y : ℝ) : |clip M x-clip M y|≤|x-y| := by
  have i : LipschitzWith 1 (clip M) := (LipschitzWith.id.max_const (-M)).min_const M
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using i.dist_le_mul x y

structure MinAt (p a : ℝ) (w f u : ℝ → ℝ) (k : ℝ≥0) : Prop where
  lip : LipschitzWith k u
  per : Function.Periodic u p
  best : ∀ v,LipschitzWith k v → Function.Periodic v p → cost p a w f u≤cost p a w f v

@[fun_prop] theorem residual (i : Continuous w) (j : Continuous f) (d : Continuous u) :
    Continuous (fun s => w s*(u s-f s)^2) := by fun_prop

theorem restricted (q : 0≤p) (r : 0≤a) (k : ℝ≥0) (m : 0≤M)
    (cw : Continuous w) (pw : ∀ x, 0≤w x) (cf : Continuous f) (b : ∀ x,|f x|≤M) :
    ∃ u, MinAt p a w f u k ∧ ∀ x, |u x|≤M := by
  obtain ⟨u,⟨i,j,l⟩,d⟩ := exists_box q r k m cw cf
  refine ⟨u,⟨i,j,fun v hv pv => ?_⟩,l⟩
  let z s := clip M (v s)
  have sl : LipschitzWith k z := (hv.max_const (-M)).min_const M
  have sp : Function.Periodic z p := fun s => by simp only [z,pv s]
  refine (d z ⟨sl,sp,fun s => clip_in m _⟩).trans (add_le_add (mul_le_mul_of_nonneg_left
    (contract q sl hv (fun _ _ => clip_contract _ _ _)) r) ?_)
  apply intervalIntegral.integral_mono_on q ((residual cw cf sl.continuous).intervalIntegrable _ _)
    ((residual cw cf hv.continuous).intervalIntegrable _ _)
  intro s _
  apply mul_le_mul_of_nonneg_left _ (pw s)
  have t := clip_contract M (v s) (f s)
  rw [clip_fix (b s)] at t
  exact sq_le_sq.mpr t

end Variation

end

/-! ## Comparison for different scalar targets and different weights -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem ordered (q : 0<p) (cf : Continuous f) (cg : Continuous g)
    (pf : Function.Periodic f p) (pg : Function.Periodic g p)
    (m : ∀ s,g s≤f s) (b : (∫ s in 0..p,f s)≤∫ s in 0..p,g s) (s : ℝ) : f s=g s := by
  by_contra z
  have n := (m s).lt_of_ne (Ne.symm z)
  have d : Function.Periodic (fun s => f s-g s) p :=
    fun x => by simp only [pf x,pg x]
  have j : 0< ∫ x in s..s+p, f x-g x :=
    intervalIntegral.integral_pos (lt_add_of_pos_right _ q) (cf.sub cg).continuousOn
      (fun x _ => sub_nonneg.mpr (m x)) ⟨s,⟨le_rfl,le_add_of_nonneg_right q.le⟩,sub_pos.mpr n⟩
  rw [d.intervalIntegral_add_eq s 0,zero_add,
    intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)] at j
  exact (sub_nonpos.mpr b).not_gt j

theorem comparison {z : ℝ → ℝ}
    (q : 0<p) (r : 0≤a) (cw : Continuous w) (cz : Continuous z) (cf : Continuous f)
    (cg : Continuous g) (pw : Function.Periodic w p) (pz : Function.Periodic z p)
    (pf : Function.Periodic f p) (pg : Function.Periodic g p)
    (i : MinAt p a w f u k) (j : MinAt p a z g v k)
    (test : ∀ s,v s < u s → z s*(u s+v s-2*g s)<w s*(u s+v s-2*f s)) :
    ∀ s,u s≤v s := by
  let lo s := min (u s) (v s)
  let hi s := max (u s) (v s)
  have l : LipschitzWith k lo := by simpa only [max_self] using i.lip.min j.lip
  have h : LipschitzWith k hi := by simpa only [max_self] using i.lip.max j.lip
  have pl : Function.Periodic lo p := fun s => by simp only [lo,i.per s,j.per s]
  have ph : Function.Periodic hi p := fun s => by simp only [hi,i.per s,j.per s]
  let T (s) := w s*(u s-f s)^2+z s*(v s-g s)^2
  let R (s) := w s*(lo s-f s)^2+z s*(hi s-g s)^2
  have strict (s) (d : v s<u s) : R s<T s := by
    simp only [T,R,lo,hi,min_eq_right d.le,max_eq_left d.le]
    linarith only [mul_pos (sub_pos.mpr d) (sub_pos.mpr (test s d))]
  have le (s) : R s≤T s := by
    rcases lt_or_ge (v s) (u s) with d|d
    · exact (strict s d).le
    simp only [R,T,lo,hi,min_eq_left d,max_eq_right d,le_refl]
  have i1 := residual cw cf i.lip.continuous
  have i2 := residual cz cg j.lip.continuous
  have j1 := residual cw cf l.continuous
  have j2 := residual cz cg h.continuous
  have b : (∫ s in 0..p,T s)≤∫ s in 0..p,R s := by
    unfold T R
    rw [intervalIntegral.integral_add (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
      intervalIntegral.integral_add (j1.intervalIntegrable _ _) (j2.intervalIntegrable _ _)]
    have v0 : tv p lo+tv p hi≤tv p u+tv p v := lattice q.le i.lip j.lip
    have y := add_le_add (i.best lo l pl) (j.best hi h ph)
    unfold cost penalty at y
    linarith only [y,mul_le_mul_of_nonneg_left v0 r]
  have pt : Function.Periodic T p :=
    fun s => by simp only [T,pw s,pz s,pf s,pg s,i.per s,j.per s]
  have pr : Function.Periodic R p :=
    fun s => by simp only [R,pw s,pz s,pf s,pg s,pl s,ph s]
  intro s
  by_contra! d
  exact (strict s d).ne' (ordered q (i1.add i2) (j1.add j2) pt pr le b s)

end Variation

end

/-! ## Domain shifts and target translations of the variational problem -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem shift_lip (d : LipschitzWith k f) (t : ℝ) : LipschitzWith k (fun x => f (x+t)) :=
  LipschitzWith.of_dist_le_mul (fun x y => by
    simpa only [dist_add_right] using d.dist_le_mul (x+t) (y+t))

theorem raise_lip (d : LipschitzWith k f) (t : ℝ) : LipschitzWith k (fun x => f x+t) :=
  LipschitzWith.of_dist_le_mul (fun x y => by rw [dist_add_right];exact d.dist_le_mul x y)

theorem tv_equal (p : ℝ) (d : LipschitzWith k f) (e : LipschitzWith j g)
    (h : ∀ c,mean p c f=mean p c g) : tv p f=tv p g :=
  tendsto_nhds_unique ((mean_limit p d).congr' (Eventually.of_forall h)) (mean_limit p e)

theorem avg_shift (p : ℝ) (z : Function.Periodic f p) (t : ℝ) :
    (∫ x in 0..p,f (x+t))=∫ x in 0..p,f x := by
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm p t,z.intervalIntegral_add_eq t 0,zero_add]

theorem cost_shift (pw : Function.Periodic w p) (pf : Function.Periodic f p)
    (pu : Function.Periodic u p) (d : LipschitzWith k u) (a t : ℝ) :
    cost p a (fun s => w (s+t)) (fun s => f (s+t)) (fun s => u (s+t))=cost p a w f u := by
  have v : tv p (fun s => u (s+t))=tv p u := by
    apply tv_equal p (shift_lip d t) d
    intro c
    have h : Function.Periodic (diff u c) p := fun s => by
      unfold diff
      rw [add_right_comm s p c,pu (s+c),pu s]
    convert! avg_shift p h t using 1
    simp only [mean,diff,add_right_comm _ c t]
  unfold cost penalty
  rw [v]
  exact congrArg (_+·) (avg_shift p (show Function.Periodic (fun s => w s*(u s-f s)^2) p
    from fun s => by simp only [pf s,pw s,pu s]) t)

theorem cost_raise (w f : ℝ → ℝ) (d : LipschitzWith k u) (p a t : ℝ) :
    cost p a w (fun s => f s+t) (fun s => u s+t)=cost p a w f u := by
  have v : tv p (fun s => u s+t)=tv p u :=
    tv_equal _ (raise_lip d t) d (fun c => by simp only [mean,diff,add_sub_add_right_eq_sub])
  simp only [cost,penalty,v,add_sub_add_right_eq_sub]

theorem MinAt.shift (i : MinAt p a w f u k)
    (pw : Function.Periodic w p) (pf : Function.Periodic f p) (t : ℝ) :
    MinAt p a (fun s => w (s+t)) (fun s => f (s+t)) (fun s => u (s+t)) k := by
  refine ⟨shift_lip i.lip _,i.per.add_const _,fun v d z => ?_⟩
  rw [cost_shift pw pf i.per i.lip]
  have j := cost_shift pw pf (z.add_const (-t)) (shift_lip d (-t)) a t
  simp only [add_neg_cancel_right] at j
  rw [j]
  exact i.best _ (shift_lip d _) (z.add_const _)

theorem MinAt.raise (i : MinAt p a w f u k) (t : ℝ) :
    MinAt p a w (fun s => f s+t) (fun s => u s+t) k := by
  refine ⟨raise_lip i.lip _,fun s => by simp only [i.per s],fun v d z => ?_⟩
  rw [cost_raise _ _ i.lip]
  have j := cost_raise w f (raise_lip d (-t)) p a t
  simp only [neg_add_cancel_right] at j
  rw [j]
  exact i.best _ (raise_lip d _) (fun s => by simp only [z s])
end Variation

end

/-! ## The Lipschitz bound for minimizers is independent of the constraint -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem test_shift {A B X Y d : ℝ} (l : 0<L) (b : L≤B) (r : 0<h)
    (m : 0≤M) (j : 0≤K) (w : 0≤H) (defd : d=(K+2*M*H/L+1)*h)
    (a : |A-B|≤H*h) (t : |x-y|≤K*h) (bx : |x|≤M)
    (u : |X|≤M) (v : |Y|≤M) (o : Y+d<X) :
    B*(X+(Y+d)-2*(y+d)) < A*(X+(Y+d)-2*x) := by
  have z : 0≤d := by rw [defd];positivity
  have p : |X+(Y+d)-2*x|≤4*M := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp bx).1,(abs_le.mp bx).2,(abs_le.mp u).1,
      (abs_le.mp u).2,(abs_le.mp v).1,z,o]
  have i := mul_le_mul a p (abs_nonneg _) (mul_nonneg w r.le)
  rw [←abs_mul] at i
  have c : L*d=L*K*h+2*M*H*h+L*h := by rw [defd];field_simp
  have y1 : 0≤d-(x-y) := by
    rw [defd]
    linarith only [(abs_le.mp t).2,show 0≤2*M*H/L*h by positivity,r]
  linarith only [(abs_le.mp i).1,c,mul_pos l r,
    mul_le_mul_of_nonneg_left (abs_le.mp t).2 l.le,mul_le_mul_of_nonneg_right b y1]

theorem shift_estimate (q : 0<p) (r : 0≤a) (l : 0<L)
    (dw : LipschitzWith j w) (df : LipschitzWith k f)
    (pw : Function.Periodic w p) (pf : Function.Periodic f p)
    (wl : ∀ s,L≤w s) (bf : ∀ s,|f s|≤M)
    {i : ℝ≥0} (h : MinAt p a w f u i) (bu : ∀ s, |u s|≤M) (x y : ℝ) :
    u x-u y≤((k:ℝ)+2*M*j/L+1)*|x-y| := by
  by_cases z : x=y
  · simp [z]
  let d := ((k:ℝ)+2*M*j/L+1)*|x-y|
  let t := x-y
  have o := comparison q r (shift_lip dw t).continuous dw.continuous
    (shift_lip df t).continuous (raise_lip df d).continuous (pw.add_const t)
    pw (pf.add_const t) (show Function.Periodic (fun s => f s+d) p from
      fun s => by simp only [pf s]) (h.shift pw pf t) (h.raise d)
    (fun s t0 => test_shift l (wl _) (abs_pos.mpr (sub_ne_zero.mpr z))
      ((abs_nonneg _).trans (bf 0)) k.coe_nonneg j.coe_nonneg rfl
      (by simpa only [Real.dist_eq,add_sub_cancel_left] using dw.dist_le_mul (s+t) s)
      (by simpa only [Real.dist_eq,add_sub_cancel_left] using df.dist_le_mul (s+t) s)
      (bf _) (bu _) (bu _) t0) y
  rw [show y+t=x by unfold t;ring] at o
  exact sub_le_iff_le_add'.mpr o
end Variation

end

/-! ## Existence against every periodic Lipschitz competitor -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

structure Fit (p a : ℝ) (w f u : ℝ → ℝ) : Prop where
  lip : ∃ k : ℝ≥0,LipschitzWith k u
  per : Function.Periodic u p
  best : ∀ {k : ℝ≥0} (v), LipschitzWith k v → Function.Periodic v p →
    cost p a w f u≤cost p a w f v

theorem fit_exists (q : 0<p) (r : 0≤a) (l : 0<L)
    (dw : LipschitzWith j w) (df : LipschitzWith k f)
    (pw : Function.Periodic w p) (pf : Function.Periodic f p)
    (wl : ∀ s,L≤w s) (bf : ∀ s,|f s|≤M) :
    ∃ u, Fit p a w f u := by
  have pos (s) := l.le.trans (wl s)
  have m := (abs_nonneg _).trans (bf 0)
  let b : ℝ≥0 := ⟨(k:ℝ)+2*M*j/L+1,by positivity⟩
  obtain ⟨u,h,_⟩ := restricted q.le r b m dw.continuous pos df.continuous bf
  refine ⟨u,⟨⟨b,h.lip⟩,h.per,?_⟩⟩
  intro i v d z
  obtain ⟨y,g,a⟩ := restricted q.le r i m dw.continuous pos df.continuous bf
  have s := shift_estimate q r l dw df pw pf wl bf g a
  have p : LipschitzWith b y := by
    apply LipschitzWith.of_dist_le_mul
    intro x t
    rw [Real.dist_eq,Real.dist_eq,abs_le]
    exact ⟨neg_le.mp (by rw [neg_sub,abs_sub_comm x t];exact s t x),s x t⟩
  exact (h.best y p g.per).trans (g.best v d z)

theorem fit_periodic (q : 0<p) (r : 0≤a)
    (dw : LipschitzWith j w) (df : LipschitzWith k f)
    (pw : Function.Periodic w p) (pf : Function.Periodic f p)
    (l : ∀ s,0<w s) : ∃ u, Fit p a w f u := by
  obtain ⟨x,d⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc 0 p).Nonempty from ⟨0,le_rfl,q.le⟩) dw.continuous.continuousOn |>.imp
      (fun _ y => y.2)
  obtain ⟨y,_,b⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 p).Nonempty from ⟨0,le_rfl,q.le⟩) df.continuous.abs.continuousOn
  apply fit_exists q r (l x) dw df pw pf (M:=|f y|)
  · intro s
    obtain ⟨t,i,e⟩ := pw.exists_mem_Ico q s 0
    rw [zero_add] at i
    rw [e]
    exact d (Ico_subset_Icc_self i)
  intro s
  obtain ⟨t,i,e⟩ := pf.exists_mem_Ico q s 0
  rw [zero_add] at i
  rw [e]
  exact b (Ico_subset_Icc_self i)
end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.lattice
#print axioms LengthGrowth.LongChords.Variation.contract
#print axioms LengthGrowth.LongChords.Variation.restricted
#print axioms LengthGrowth.LongChords.Variation.comparison
#print axioms LengthGrowth.LongChords.Variation.MinAt.shift
#print axioms LengthGrowth.LongChords.Variation.MinAt.raise
#print axioms LengthGrowth.LongChords.Variation.shift_estimate
#print axioms LengthGrowth.LongChords.Variation.fit_periodic

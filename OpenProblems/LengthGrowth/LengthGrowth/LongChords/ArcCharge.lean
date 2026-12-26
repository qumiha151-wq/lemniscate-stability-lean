import LengthGrowth.LongChords.FreeDiscrepancy

/-! # Cancellation and local charge control for periodic scalar minimizers -/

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

def charge (w f u : ℝ → ℝ) (s : ℝ) := w s*(u s-f s)

theorem Fit.cq (i : Fit p a w f u) (b : Problem p a w f) :
    Continuous (charge w f u) := by
  obtain ⟨k,d⟩ := i.lip
  exact b.cw.mul (d.continuous.sub b.cf)

theorem Fit.pq (i : Fit p a w f u) (b : Problem p a w f) :
    Function.Periodic (charge w f u) p :=
  fun x => by simp only [charge,b.pw x,i.per x,b.pf x]

theorem Fit.perturb (i : Fit p a w f u) (b : Problem p a w f)
    (d : LipschitzWith j v) (pv : Function.Periodic v p) (t : ℝ) :
    0≤a*|t| *tv p v+2*t*(∫ x in 0..p,charge w f u x*v x)+
      t^2*(∫ x in 0..p,w x*v x^2) := by
  obtain ⟨k,du⟩ := i.lip
  have dt := times_lip d t
  have pc : Function.Periodic (fun x => u x+t*v x) p :=
    fun x => by simp only [i.per x,pv x]
  have l := i.best _ (du.add dt) pc
  have m := tv_plus b.period.le du dt
  rw [tv_times d] at m
  have c₁ := residual b.cw b.cf du.continuous
  have c₂ : Continuous (fun x => 2*t*(charge w f u x*v x)) := ((i.cq b).mul d.continuous).const_mul (2*t)
  have c₃ : Continuous (fun x => t^2*(w x*v x^2)) := (b.cw.mul (d.continuous.pow 2)).const_mul (t^2)
  have e : penalty p w f (fun x => u x+t*v x)=penalty p w f u+
      2*t*(∫ x in 0..p,charge w f u x*v x)+t^2*(∫ x in 0..p,w x*v x^2) := by
    unfold penalty
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
      ←intervalIntegral.integral_add (IntervalIntegrable.add (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _)) (c₃.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [charge]
    ring
  unfold cost at l
  rw [e] at l
  linarith only [l,mul_le_mul_of_nonneg_left m b.coeff]

theorem first_order {A B C : ℝ}
    (l : ∀ t : ℝ,0≤A*|t|+2*t*B+t^2*C) :
    2*|B|≤A := by
  have h : Tendsto (fun t : ℝ => A+t*C) (𝓝[>] 0) (𝓝 A) := by
    simpa using tendsto_const_nhds (x:=A) |>.add
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).mul_const C)
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht
  have v : 0<t := ht
  have m := l (-t)
  have n := l t
  rw [abs_neg,abs_of_pos v] at m
  rw [abs_of_pos v] at n
  apply le_of_mul_le_mul_left _ v
  rcases le_total 0 B with y|y
  · rw [abs_of_nonneg y];linarith only [m]
  rw [abs_of_nonpos y];linarith only [n]

theorem Fit.first (i : Fit p a w f u) (b : Problem p a w f)
    (d : LipschitzWith j v) (pv : Function.Periodic v p) :
    2*|∫ x in 0..p,charge w f u x*v x|≤a*tv p v :=
  first_order (C:=∫ x in 0..p,w x*v x^2) (fun t => by
    rw [mul_right_comm a]
    exact i.perturb b d pv t)

theorem Fit.neutral (i : Fit p a w f u) (b : Problem p a w f) :
    (∫ x in 0..p,charge w f u x)=0 := by
  have l := i.first b (LipschitzWith.const (α:=ℝ) (1:ℝ)) (fun _ => rfl)
  simp only [mul_one,tv,deriv_const',abs_zero,intervalIntegral.integral_zero,mul_zero] at l
  exact abs_nonpos_iff.mp (by linarith only [l])

end Variation

end

/-! ## Periodic approximations to interval indicators -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

def hat (p x r h t : ℝ) := (-1/h)*valley p x r h t+1

theorem hat_range (p x r : ℝ) (i : 0<h) (t : ℝ) : |hat p x r h t|≤1 := by
  have l : 0≤valley p x r h t := le_min (le_max_right _ _) i.le
  have u : valley p x r h t≤h := min_le_right _ _
  unfold hat
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [l,u,i]

theorem hat_limit (q : 0<p) (r : ℝ) (g : |t-x|≤p/2) (f : ℝ → ℝ) :
    Tendsto (fun h => f t*hat p x r h t) (𝓝[>] 0)
      (𝓝 (Set.indicator (Icc (x-r) (x+r)) f t)) := by
  apply tendsto_const_nhds.congr'
  by_cases m : t ∈ Icc (x-r) (x+r)
  · have o : |t-x|≤r := abs_le.mpr ⟨by linarith [m.1],by linarith [m.2]⟩
    filter_upwards [self_mem_nhdsWithin] with h e
    simp only [Set.indicator_of_mem m,hat,valley_at q _ _ g,max_eq_right (sub_nonpos.mpr o),
      min_eq_left (le_of_lt (show 0<h from e)),mul_zero,zero_add,mul_one]
  have o : r < |t-x| := by
    by_contra! d
    exact m ⟨by linarith [(abs_le.mp d).1],by linarith [(abs_le.mp d).2]⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (sub_pos.mpr o))] with h e s
  have v : 0<h := e
  rw [Set.indicator_of_notMem m,hat,valley_at q _ _ g,max_eq_left (sub_nonneg.mpr o.le),
    min_eq_right (le_of_lt (show h < |t-x|-r from s)),div_mul_cancel₀ _ v.ne',neg_add_cancel,mul_zero]

theorem hat_integral (q : 0<p) (cf : Continuous f) (x r : ℝ) :
    Tendsto (fun h => ∫ t in x-p/2..x+p/2,f t*hat p x r h t) (𝓝[>] 0)
      (𝓝 (∫ t in x-p/2..x+p/2, Set.indicator (Icc (x-r) (x+r)) f t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => |f t|)
    (Eventually.of_forall (fun h => (cf.mul
      (raise_lip (times_lip (valley_lip q x r h) (-1/h)) 1).continuous).aestronglyMeasurable))
    _ (cf.abs.intervalIntegrable _ _)
  · apply Eventually.of_forall
    intro t e
    rw [uIoc_of_le (by linarith)] at e
    exact hat_limit q r (abs_le.mpr ⟨by linarith only [e.1],by linarith only [e.2]⟩) f
  filter_upwards [self_mem_nhdsWithin] with h v
  apply Eventually.of_forall
  intro t _
  change ‖f t*hat p x r h t‖≤_
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hat_range _ _ _ v _)

end Variation

end

/-! ## A scale-independent charge bound on every lifted arc -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem indicator_period (q : 0<p) (x : ℝ) (l : 0≤r) (m : r<p/2) (f : ℝ → ℝ) :
    (∫ t in x-p/2..x+p/2, Set.indicator (Icc (x-r) (x+r)) f t)=
     ∫ t in x-r..x+r,f t := by
  have h : Icc (x-r) (x+r) ⊆ Ioc (x-p/2) (x+p/2) := by
    intro t ht
    exact ⟨by linarith only [m,ht.1],by linarith only [m,ht.2]⟩
  rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr h,integral_Icc_eq_integral_Ioc]

theorem Fit.centered (i : Fit p a w f u) (b : Problem p a w f)
    (x : ℝ) (l : 0≤r) (m : r<p/2) :
    |∫ t in x-r..x+r,charge w f u t|≤a := by
  have q := b.period
  have H := hat_integral q (i.cq b) x r
  rw [indicator_period q x l m] at H
  apply le_of_tendsto H.abs
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (sub_pos.mpr m))] with h d e
  have v : 0<h := d
  have y : r+h≤p/2 := by linarith only [show h<p/2-r from e]
  have j := valley_lip q x r h
  have k := times_lip j (-1/h)
  have ph : Function.Periodic (hat p x r h) p :=
    fun s => by simp only [hat,valley_per p x r h s]
  have pc : Function.Periodic (fun t => charge w f u t * hat p x r h t) p :=
    fun s => by simp only [i.pq b s,ph s]
  have o : tv p (hat p x r h)=2 := by
    unfold hat
    rw [tv_translate k,tv_times j,valley_tv q l v.le y,abs_div,abs_neg,abs_one,abs_of_pos v]
    field_simp
  have c := i.first b (raise_lip k 1) ph
  change 2*|∫ t in 0..p,charge w f u t * hat p x r h t|≤a*tv p (hat p x r h) at c
  rw [o] at c
  have z := pc.intervalIntegral_add_eq (x-p/2) 0
  rw [zero_add,show x-p/2+p=x+p/2 by ring] at z
  simp only [z]
  linarith only [c]

theorem Fit.arc (i : Fit p a w f u) (b : Problem p a w f) (x y : ℝ) :
    |∫ t in x..y,charge w f u t|≤a := by
  have d := (i.cq b).intervalIntegrable (μ:=volume)
  let R s := ∫ t in x..s,charge w f u t
  have h : Function.Periodic R p := by
    intro s
    unfold R
    rw [←intervalIntegral.integral_add_adjacent_intervals (d x s) (d s (s+p)),
      (i.pq b).intervalIntegral_add_eq s 0,zero_add,i.neutral b,add_zero]
  obtain ⟨t,m,e⟩ := h.exists_mem_Ico b.period y x
  change |R y|≤a
  rw [e]
  have l := i.centered b ((t+x)/2) (show 0≤(t-x)/2 by linarith only [m.1])
    (by linarith only [m.2])
  rw [show (t+x)/2-(t-x)/2=x by ring, show (t+x)/2+(t-x)/2=t by ring] at l
  exact l

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.Fit.first
#print axioms LengthGrowth.LongChords.Variation.Fit.neutral
#print axioms LengthGrowth.LongChords.Variation.hat_integral
#print axioms LengthGrowth.LongChords.Variation.Fit.arc

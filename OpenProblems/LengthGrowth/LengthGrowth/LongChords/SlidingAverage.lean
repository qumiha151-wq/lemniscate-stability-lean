import LengthGrowth.LongChords.ArcCharge

/-! # Small Lipschitz shifts control the large-force contribution -/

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

theorem periodic_lip_of_deriv {F : ℝ → ℝ} (q : 0<p)
    (d : ∀ x,HasDerivAt F (f x) x) (cf : Continuous f) (pf : Function.Periodic f p) :
    ∃ k : ℝ≥0,LipschitzWith k F := by
  obtain ⟨x,_,m⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 p).Nonempty from ⟨0,le_rfl,q.le⟩) cf.norm.continuousOn
  refine ⟨‖f x‖₊,lipschitzWith_of_nnnorm_deriv_le
    (fun y => (d y).differentiableAt) ?_⟩
  intro y
  rw [(d y).deriv]
  obtain ⟨s,b,e⟩ := pf.exists_mem_Ico q y 0
  rw [zero_add] at b
  rw [e]
  exact NNReal.coe_le_coe.mp (m (Ico_subset_Icc_self b))

theorem slide (q : 0<p) (cf : Continuous f) (pf : Function.Periodic f p)
    (n : ∀ x,0≤f x) (d : LipschitzWith k u) (m : (k:ℝ)≤1/2)
    (pu : Function.Periodic u p) :
    (∫ x in 0..p,f (x+u x))≤2*(∫ x in 0..p,f x) := by
  let P (x) := ∫ s in 0..x,f s
  have a (x) : HasDerivAt P (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  obtain ⟨b,h⟩ := periodic_lip_of_deriv q a cf pf
  let Y (x : ℝ) := x+u x
  have l : LipschitzWith (1+k) Y := LipschitzWith.id.add d
  have fin : IntervalIntegrable (deriv (P ∘ Y)) volume 0 p :=
    (h.comp l).lipschitzOnWith.absolutelyContinuousOnInterval.intervalIntegrable_deriv
  have w : (∫ x in 0..p,deriv (P ∘ Y) x)=∫ x in 0..p,f x := by
    have e : Y p=Y 0+p := by
      simp only [Y,zero_add,show u p=u 0 by simpa using pu 0,add_comm]
    rw [displacement (h.comp l),Function.comp_apply,Function.comp_apply,e]
    unfold P
    rw [intervalIntegral.integral_interval_sub_left (cf.intervalIntegrable _ _)
      (cf.intervalIntegrable _ _),pf.intervalIntegral_add_eq (Y 0) 0,zero_add]
  rw [←w,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_ae q.le ((cf.comp l.continuous).intervalIntegrable _ _)
    (fin.const_mul 2)
  filter_upwards [d.ae_differentiableAt_real] with x hx
  have e : HasDerivAt Y (1+deriv u x) x := (hasDerivAt_id' x).add hx.hasDerivAt
  change f (Y x)≤2*deriv (P ∘ Y) x
  rw [((a (Y x)).comp x e).deriv]
  have j := (norm_deriv_le_of_lipschitz (x₀:=x) d).trans m
  rw [Real.norm_eq_abs] at j
  nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp j).1 (n (Y x))]

end Variation

end

/-! ## Integrated bound for sliding averages -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

def avg (u f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..1, f (x+(t/256)*|u x|)

theorem slide_abs (d : LipschitzWith 1 u) : LipschitzWith 1 (fun x => |u x|) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [←Real.dist_eq];exact d.dist_le_mul x y)

theorem scan_joint (cu : Continuous u) (cf : Continuous f) :
    Continuous (Function.uncurry (fun x t : ℝ => f (x+(t/256)*|u x|))) := by
  change Continuous (fun z : ℝ×ℝ => f (z.1+(z.2/256)*|u z.1|))
  fun_prop

theorem avg_cont (cu : Continuous u) (cf : Continuous f) : Continuous (avg u f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun x t : ℝ => f (x+(t/256)*|u x|)) (scan_joint cu cf) continuous_const

theorem avg_total (q : 0<p) (cf : Continuous f) (pf : Function.Periodic f p)
    (n : ∀ x,0≤f x) (d : LipschitzWith 1 u) (pu : Function.Periodic u p) :
    (∫ x in 0..p,avg u f x)≤2*(∫ x in 0..p,f x) := by
  let F (x t : ℝ) := f (x+(t/256)*|u x|)
  have i : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 (1:ℝ)))) := by
    rw [Measure.prod_restrict]
    exact (ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) (scan_joint d.continuous cf).continuousOn).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have b := integral_integral_swap i
  simp_rw [←intervalIntegral.integral_of_le q.le,
    ←intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)] at b
  have c : Continuous (fun t : ℝ => ∫ x in 0..p,F x t) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun t x : ℝ => F x t) _ continuous_const
    change Continuous (fun z : ℝ×ℝ => f (z.2+(z.1/256)*|u z.2|))
    have := d.continuous
    fun_prop
  rw [show (∫ x in 0..p,avg u f x)=_ from b]
  have e := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤1 by norm_num)
    (c.intervalIntegrable _ _) (intervalIntegrable_const (c:=2*(∫ x in 0..p,f x))) (by
      intro t ht
      apply slide q cf pf n (times_lip (slide_abs d) (t/256))
      · change |t/256| * 1 ≤ (1:ℝ)/2
        rw [abs_of_nonneg (div_nonneg ht.1 (by norm_num))]
        linarith only [ht.2]
      intro x
      simp only [pu x])
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using e

end Variation

end

/-! ## Sign and size of the discrepancy along a short forward interval -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}

theorem short_sign (d : LipschitzWith 1 u) (i : y ∈ Icc x (x+ |u x|/256)) :
    |u x|/2≤(if 0≤u x then (1:ℝ) else -1)*u y := by
  have l := d.dist_le_mul y x
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_of_nonneg (sub_nonneg.mpr i.1)] at l
  split_ifs with h
  · rw [abs_of_nonneg h] at i ⊢
    linarith only [i.2,(abs_le.mp l).1,h]
  rw [abs_of_neg (not_le.mp h)] at i ⊢
  linarith only [i.2,(abs_le.mp l).2,h]

def loss (u f : ℝ → ℝ) (x : ℝ) := u x^2*f x^2

theorem loss_cont (d : Continuous u) (cf : Continuous f) : Continuous (loss u f) := by
  unfold loss;fun_prop

theorem loss_pos (u f : ℝ → ℝ) (x : ℝ) : 0≤loss u f x := by
  unfold loss;positivity

theorem high_loss (d : LipschitzWith 1 u) (cf : Continuous f) (i : 0<h)
    (m : h/2 ≤ ∫ y in x..x+ |u x|/256, |f y|) :
    4096*h^2≤avg u (loss u f) x := by
  have z : 0 < |u x|/256 := by
    by_contra! e
    have r : |u x|/256=0 := le_antisymm e (by positivity)
    rw [r,add_zero,intervalIntegral.integral_same] at m
    linarith only [i,m]
  let Y (t : ℝ) := x+(t/256)* |u x|
  have tr (t : ℝ) : Y t=x+(|u x|/256)*t := by unfold Y;ring
  have e : 16384*h*(|u x|/256)*(∫ t in (0:ℝ)..1, |f (Y t)|) =
      16384*h*(∫ y in x..x+ |u x|/256, |f y|) := by
    simp_rw [tr]
    rw [intervalIntegral.integral_comp_add_mul (fun t => |f t|) z.ne',mul_zero,add_zero,
      mul_one,smul_eq_mul]
    rw [mul_assoc (16384*h),←mul_assoc _ _ (∫ y in x..x+ |u x|/256, |f y|),mul_inv_cancel₀ z.ne',one_mul]
  have cy : Continuous Y := by unfold Y;fun_prop
  have r : Continuous (fun t => loss u f (Y t)) := (loss_cont d.continuous cf).comp cy
  have b : (∫ t in (0:ℝ)..1,16384*h*(|u x|/256)* |f (Y t)|)≤
      ∫ t in (0:ℝ)..1,4096*h^2+loss u f (Y t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (((cf.comp cy).abs.const_mul _).intervalIntegrable _ _)
      ((continuous_const.add r).intervalIntegrable _ _)
    intro t ht
    have y : Y t ∈ Icc x (x+ |u x|/256) := by
      rw [tr]
      exact ⟨le_add_of_nonneg_right (mul_nonneg z.le ht.1),
        add_le_add_right (mul_le_of_le_one_right z.le ht.2) _⟩
    have o : |u x|/2≤|u (Y t)| := (short_sign d y).trans (by
      split_ifs <;> simp only [one_mul,neg_mul] <;> first | exact le_abs_self _ | exact neg_le_abs _)
    have n := mul_le_mul_of_nonneg_left o (show 0≤128*h* |f (Y t)| by positivity)
    change 16384*h*(|u x|/256)* |f (Y t)|≤4096*h^2+loss u f (Y t)
    unfold loss
    linarith only [n,sq_nonneg (64*h- |u (Y t)| * |f (Y t)|),
      show (|u (Y t)| * |f (Y t)|)^2=u (Y t)^2*f (Y t)^2 by rw [mul_pow,sq_abs,sq_abs]]
  rw [intervalIntegral.integral_const_mul,e,intervalIntegral.integral_add intervalIntegrable_const
    (r.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,one_smul] at b
  change _≤4096*h^2+avg u (loss u f) x at b
  linarith only [b,mul_le_mul_of_nonneg_left m i.le]

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.slide
#print axioms LengthGrowth.LongChords.Variation.avg_total
#print axioms LengthGrowth.LongChords.Variation.high_loss

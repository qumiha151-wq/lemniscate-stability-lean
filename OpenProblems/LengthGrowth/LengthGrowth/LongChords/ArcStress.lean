import LengthGrowth.LongChords.SlidingAverage

/-! # Local elastic stress and integrated absorption on one arclength period -/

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
variable {Y : ClosedFrenetCurve} {q d z : ℝ}

theorem force_per (Y : ClosedFrenetCurve) : Function.Periodic Y.force Y.period := by
  have e : Y.curvature₂ = deriv Y.curvature₁ :=
    funext (fun s => (Y.curvature₁_deriv s).deriv.symm)
  intro s
  simp only [ClosedFrenetCurve.force,e,shifted Y.curvature₁_periodic s,Y.curvature_periodic s]

theorem stress_change (Y : ClosedFrenetCurve) (b : x≤y) :
    |‖Y.stress y‖-‖Y.stress x‖|≤∫ t in x..y,|Y.force t| := by
  have c : Continuous (fun t => (Y.force t:ℂ)*Y.normal t) :=
    (Complex.continuous_ofReal.comp Y.force_continuous).mul (continuous_const.mul Y.tangent_continuous)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x) (b:=y)
    (fun t _ => Y.stress_deriv t) (c.intervalIntegrable _ _)
  apply (abs_norm_sub_norm_le _ _).trans
  rw [←e]
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Y.normal_unit,mul_one] using
    intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
      (f:=fun t => (Y.force t:ℂ)*Y.normal t) b

theorem stress_range (i : ‖Y.stress x‖=H^2)
    (l : (∫ t in x..y, |Y.force t|) ≤ H^2/2)
    (e : s ∈ Icc x y) :
    H^2/2≤‖Y.stress s‖ ∧ ‖Y.stress s‖≤2*H^2 := by
  have d := (stress_change Y e.1).trans ((intervalIntegral.integral_mono_interval
    (le_refl x) e.1 e.2 (Eventually.of_forall (fun t => abs_nonneg (Y.force t)))
      (Y.force_continuous.abs.intervalIntegrable x y)).trans l)
  rw [i,abs_le] at d
  exact ⟨by linarith only [d.1],by linarith only [d.2,sq_nonneg H]⟩

theorem stress_components (Y : ClosedFrenetCurve) (s : ℝ) :
    Y.curvature s^2/2≤‖Y.stress s‖ ∧ |Y.curvature₁ s|≤‖Y.stress s‖ := by
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Y.stress_norm_sq]
    linarith only [sq_nonneg (Y.curvature₁ s)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Y.stress_norm_sq,sq_abs]
  exact le_add_of_nonneg_right (by positivity)

theorem kp_bound (o : 0≤H) (e : ‖Y.stress s‖≤2*H^2) :
    |Y.curvature s|≤2*H ∧ |Y.curvature s*Y.curvature₁ s|≤4*H^3 := by
  obtain ⟨a,b⟩ := stress_components Y s
  have k : |Y.curvature s|≤2*H := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [a,e]
  refine ⟨k,?_⟩
  rw [abs_mul]
  exact (mul_le_mul k (b.trans e) (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Variation

end

/-! ## A short-interval energy lower bound from the derivative of curvature times its derivative -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {Y : ClosedFrenetCurve} {q d z : ℝ}

def drift (Y : ClosedFrenetCurve) (s : ℝ) :=
  ‖Y.stress s‖^2-3/4*Y.curvature s^4+Y.curvature s*Y.force s

theorem drift_deriv (Y : ClosedFrenetCurve) (s : ℝ) :
    HasDerivAt (fun t => Y.curvature t * Y.curvature₁ t) (drift Y s) s := by
  apply ((Y.curvature_deriv s).mul (Y.curvature₁_deriv s)).congr_deriv
  rw [drift,Y.stress_norm_sq,ClosedFrenetCurve.force];ring

theorem drift_bound (o : 0≤H) (l : H^2/2≤‖Y.stress s‖) (r : ‖Y.stress s‖≤2*H^2) :
    H^4/4≤drift Y s+3*H^2*Y.curvature s^2+2*H* |Y.force s| := by
  have a := (kp_bound o r).1
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at b
  have e := mul_le_mul_of_nonneg_right a (abs_nonneg (Y.force s))
  rw [←abs_mul] at e
  unfold drift
  linarith only [pow_le_pow_left₀ (by positivity) l 2,
    mul_le_mul_of_nonneg_right b (sq_nonneg (Y.curvature s)),e,neg_le_abs (Y.curvature s*Y.force s)]

theorem flat_force (o : 0<H) (i : ‖Y.stress x‖=H^2) (m : x≤y)
    (l : (∫ t in x..y, |Y.force t|) ≤ H^2/2) :
    H^2/4*(y-x)≤9*H+3*(∫ t in x..y, Y.curvature t^2) := by
  have b (s) (e : s ∈ Icc x y) := stress_range i l e
  have a₁ := (kp_bound o.le (b x ⟨le_rfl,m⟩).2).2
  have a₂ := (kp_bound o.le (b y ⟨m,le_rfl⟩).2).2
  have d : Continuous (drift Y) := by
    have := Y.stress_continuous
    have := Y.curvature_continuous
    have := Y.force_continuous
    unfold drift
    fun_prop
  have e : Continuous (fun t => 3*H^2*Y.curvature t^2) :=
    (Y.curvature_continuous.pow 2).const_mul _
  have f : Continuous (fun t => 2*H* |Y.force t|) := Y.force_continuous.abs.const_mul _
  have k₁ := d.intervalIntegrable x y (μ:=volume)
  have k₂ := e.intervalIntegrable x y (μ:=volume)
  have k₃ := f.intervalIntegrable x y (μ:=volume)
  have u := intervalIntegral.integral_mono_on m intervalIntegrable_const ((k₁.add k₂).add k₃)
    (fun s z => drift_bound o.le (b s z).1 (b s z).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add (k₁.add k₂) k₃,
    intervalIntegral.integral_add k₁ k₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => drift_deriv Y t) k₁,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at u
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos o)
  linarith only [u,(abs_le.mp a₁).1,(abs_le.mp a₂).2,mul_le_mul_of_nonneg_left l o.le]

end Variation

end

/-! ## Local charge limits the discrepancy on an interval of small force -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {Y : ClosedFrenetCurve} {q d z : ℝ}

def density (Y : ClosedFrenetCurve) (L s : ℝ) := Y.curvature s^2/2+L

theorem density_cont (Y : ClosedFrenetCurve) (L : ℝ) : Continuous (density Y L) := by
  have := Y.curvature_continuous
  unfold density
  fun_prop

structure Control (Y : ClosedFrenetCurve) (q L : ℝ) (u : ℝ → ℝ) : Prop where
  lip : LipschitzWith 1 u
  per : Function.Periodic u Y.period
  arc : ∀ x y,|∫ s in x..y,density Y L s*u s|≤q^2

theorem Control.short (c : Control Y q L u) (n : 0≤L) (x : ℝ) :
    |u x|/4*(∫ s in x..x+ |u x|/256,Y.curvature s^2)≤q^2 := by
  let y := x+ |u x|/256
  let σ := if 0≤u x then (1:ℝ) else -1
  have a : |σ| =1 := by unfold σ;split_ifs <;> norm_num
  have k : Continuous (fun s => |u x|/4*Y.curvature s^2) :=
    (Y.curvature_continuous.pow 2).const_mul _
  have g : Continuous (fun s => σ*(density Y L s*u s)) :=
    ((density_cont Y L).mul c.lip.continuous).const_mul _
  have e : (∫ s in x..y,|u x|/4*Y.curvature s^2)≤
      ∫ s in x..y,σ*(density Y L s*u s) := by
    apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right (by positivity))
      (k.intervalIntegrable _ _) (g.intervalIntegrable _ _)
    intro s m
    have z : |u x|/2≤σ*u s := short_sign c.lip m
    have o : 0≤density Y L s := by unfold density;positivity
    have l := mul_le_mul_of_nonneg_left z o
    unfold density at l ⊢
    linarith only [l,mul_nonneg (abs_nonneg (u x)) n]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at e
  apply e.trans
  apply (le_abs_self _).trans
  rw [abs_mul,a,one_mul]
  exact c.arc x y

theorem Control.low (c : Control Y q L u) (n : 0≤L) (r : 1≤q)
    (o : 0<H) (i : ‖Y.stress x‖=H^2)
    (l : (∫ t in x..x+ |u x|/256, |Y.force t|) ≤ H^2/2) :
    H* |u x|≤20000*q := by
  have f := flat_force o i (le_add_of_nonneg_right (by positivity)) l
  have d := mul_le_mul_of_nonneg_right f (abs_nonneg (u x))
  have k := c.short n x
  have b : (H* |u x|)^2≤9216*(H* |u x|)+12288*q^2 := by linarith only [d,k]
  by_contra! e
  have j := mul_lt_mul_of_pos_left e (show 0<q by linarith)
  have v := mul_lt_mul_of_pos_left e (show 0<H* |u x| by linarith only [e,r])
  have w := mul_le_mul_of_nonneg_left r (show 0≤H* |u x| by positivity)
  linarith only [b,j,v,w,sq_nonneg q]

end Variation

end

/-! ## Absorption of the stress term at a point -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {Y : ClosedFrenetCurve} {q d z : ℝ}

theorem avg_pos (u f : ℝ → ℝ) (x : ℝ) : 0≤avg u (loss u f) x :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => loss_pos _ _ _)

theorem low_young (o : 0≤H) (r : 1≤q) (n : 0<d) (b : H* |z|≤20000*q) (f : ℝ) :
    10*H^2* |z| * |f|≤100000*q*(H^2/d+d*f^2) := by
  have i : 0≤q := by linarith
  have m : 2*H* |f|≤H^2/d+d*f^2 := by
    have l := sq_nonneg (H-d* |f|)
    have y : (d* |f|)^2=d^2*f^2 := by rw [mul_pow,sq_abs]
    field_simp
    linarith only [l,y]
  linarith only [mul_le_mul_of_nonneg_left b (show 0≤H* |f| by positivity),
    mul_le_mul_of_nonneg_left m i]

theorem high_young (b : 4096*h^2≤a) (z f : ℝ) :
    10*h* |z| * |f|≤z^2*f^2/4+a/32 := by
  have v : (|z| * |f|)^2=z^2*f^2 := by rw [mul_pow,sq_abs,sq_abs]
  linarith only [b,v,sq_nonneg (|z| * |f| -20*h),sq_nonneg h]

def cross (Y : ClosedFrenetCurve) (u : ℝ → ℝ) (x : ℝ) :=
  10*‖Y.stress x‖* |u x| * |Y.force x|

theorem cross_cont (Y : ClosedFrenetCurve) (d : Continuous u) : Continuous (cross Y u) := by
  have := Y.force_continuous
  have := Y.stress_continuous
  unfold cross
  fun_prop

theorem Control.point (c : Control Y q L u) (n : 0≤L) (r : 1≤q) (v : 0<d) (x : ℝ) :
    cross Y u x≤loss u Y.force x/4+avg u (loss u Y.force) x/32+
      100000*q*(‖Y.stress x‖/d+d*Y.force x^2) := by
  let H := √‖Y.stress x‖
  have i : ‖Y.stress x‖=H^2 := (Real.sq_sqrt (norm_nonneg _)).symm
  have o : 0≤H := Real.sqrt_nonneg _
  have w : 0≤q := by linarith
  unfold cross
  by_cases e : H* |u x|≤20000*q
  · apply le_add_of_nonneg_of_le (add_nonneg (div_nonneg (loss_pos _ _ _) (by norm_num))
      (div_nonneg (avg_pos _ _ _) (by norm_num)))
    rw [i]
    exact low_young o r v e _
  have j : 0<H := lt_of_le_of_ne o (by
    intro h
    exact e (by rw [←h,zero_mul];positivity))
  have m : H^2/2≤∫ t in x..x+ |u x|/256, |Y.force t| :=
    le_of_not_ge (fun l => e (c.low n r j i l))
  apply le_add_of_le_of_nonneg _ (by positivity)
  have z := high_loss c.lip Y.force_continuous (sq_pos_of_pos j) m
  rw [i]
  exact high_young z _ _

end Variation

end

/-! ## Integrated stress absorption with a freely chosen time scale -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Variation
open scoped NNReal
variable {p a b c h s t r x y K H M L : ℝ} {f g u v w : ℝ → ℝ} {k j : ℝ≥0}
variable {Y : ClosedFrenetCurve} {q d z : ℝ}

theorem Control.integral (c : Control Y q L u) (n : 0≤L) (r : 1≤q) (v : 0<d) :
    (∫ x in 0..Y.period,cross Y u x)≤
      5/16*(∫ x in 0..Y.period,loss u Y.force x)+
        100000*q*((∫ x in 0..Y.period,‖Y.stress x‖)/d+d*Y.dissipation) := by
  let p := Y.period
  let g := loss u Y.force
  have t := loss_cont c.lip.continuous Y.force_continuous
  have per : Function.Periodic g p := fun x => by
    simp only [g,loss,c.per x,p,force_per Y x]
  have z := avg_total Y.period_pos t per (loss_pos _ _) c.lip c.per
  have b₁ : IntervalIntegrable (fun x => g x/4) volume 0 p := (t.intervalIntegrable _ _).div_const _
  have b₂ : IntervalIntegrable (fun x => avg u g x/32) volume 0 p :=
    ((avg_cont c.lip.continuous t).intervalIntegrable _ _).div_const _
  have b₃ : IntervalIntegrable (fun x => ‖Y.stress x‖/d) volume 0 p :=
    (Y.stress_continuous.norm.intervalIntegrable _ _).div_const _
  have b₄ : IntervalIntegrable (fun x => d*Y.force x^2) volume 0 p :=
    ((Y.force_continuous.pow 2).intervalIntegrable _ _).const_mul _
  have b := intervalIntegral.integral_mono_on Y.period_pos.le
    ((cross_cont Y c.lip.continuous).intervalIntegrable _ _)
    ((b₁.add b₂).add ((b₃.add b₄).const_mul (100000*q))) (fun x _ => c.point n r v x)
  rw [intervalIntegral.integral_add (b₁.add b₂) ((b₃.add b₄).const_mul (100000*q)),
    intervalIntegral.integral_add b₁ b₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add b₃ b₄,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div,intervalIntegral.integral_div,intervalIntegral.integral_div] at b
  unfold ClosedFrenetCurve.dissipation
  unfold g p at b
  linarith only [b,z]

end Variation

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Variation.stress_change
#print axioms LengthGrowth.LongChords.Variation.kp_bound
#print axioms LengthGrowth.LongChords.Variation.flat_force
#print axioms LengthGrowth.LongChords.Variation.Control.low
#print axioms LengthGrowth.LongChords.Variation.Control.point
#print axioms LengthGrowth.LongChords.Variation.Control.integral

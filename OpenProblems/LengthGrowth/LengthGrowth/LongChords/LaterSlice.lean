import LengthGrowth.LongChords.MovingChords

/-! # Upper bound at every time by comparison at a later regular slice -/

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
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}

theorem avg_contract (z : Continuous f) (u : Periodic f) (p : 0<h) :
    sq (avg h f)≤sq f := by
  have k : Continuous (fun x => f x^2) := z.pow 2
  have v : Periodic (fun x => f x^2) := fun x => congrArg (fun t => t^2) (u x)
  have m (x) := avg_square p zero_lt_one z (continuous_const (y:=1)) k (fun _ => zero_le_one)
    (fun _ => sq_nonneg _) (fun _ => by simp) (avg_const p 1 x).le
  apply le_trans _ (total_avg p k v).le
  exact total_mon ((avg_cont z h).pow 2) (avg_cont k _) (fun x => by simpa using m x)

theorem sample_contract (z : Continuous g) (u : Periodic g) (r : ∀ x,HasDerivAt f (g x) x)
    (p : 0<h) : sq (sample f h)≤sq g := by
  rw [sample,secant_avg z r]
  exact (avg_contract (avg_cont z _) (avg_per u h) p).trans (avg_contract z u p)

theorem compare_at (w : Frame h ε C d) (i : x∈Icc 0 1) (c : Continuous f)
    (e : ∀ z∈Icc 0 3,|w.X z-f z|≤m) :
    |w.P x-sample f h x|≤2*m/h := by
  unfold Frame.P sample
  rw [avg_diff w.cY (secant_cont c _)]
  apply Frame.avg_bound w.hpos (w.cY.sub (secant_cont c _))
  intro y j
  have k := w.small
  have n := w.hpos
  have a := e y ⟨i.1.trans j.1,by linarith only [i.2,j.2,k]⟩
  have b := e (y+h) ⟨by linarith only [i.1,j.1,n],by linarith only [i.2,j.2,k]⟩
  change |secant h w.X y-secant h f y|≤_
  rw [secant,secant,←sub_div,abs_div,abs_of_pos n]
  apply div_le_div_of_nonneg_right _ n.le
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]

theorem compare (w : Frame h ε C d) (z : Continuous g) (u : Periodic g)
    (r : ∀ x,HasDerivAt f (g x) x) (e : ∀ y∈Icc 0 3,|w.X y-f y|≤m) :
    sq w.P≤sq g+8*C*m/h := by
  have c := continuous_iff_continuousAt.mpr (fun x => (r x).continuousAt)
  have p : Continuous (fun x => sample f h x^2) := (avg_cont (secant_cont c _) _).pow 2
  have v : (∫ x in 0..1,w.P x^2)≤∫ x in 0..1,sample f h x^2+8*C*m/h := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (w.cP.pow 2 |>.intervalIntegrable _ _) ((p.add continuous_const).intervalIntegrable _ _)
    intro x i
    have n := mul_le_mul (w.p_abs x) (compare_at w i c e) (abs_nonneg _) (by have := w.cpos;positivity)
    rw [←abs_mul] at n
    have a := (le_abs_self _).trans n
    rw [show 8*C*m/h=2*(2*C*(2*m/h)) by ring]
    simp only [Pi.pow_apply,Pi.add_apply] at *
    linarith only [a,sq_nonneg (w.P x-sample f h x)]
  rw [intervalIntegral.integral_add (p.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul] at v
  exact v.trans (add_le_add_left (sample_contract z u r w.hpos) _)

end Evolution
end Recovery

end

/-! ## Comparison with the limiting curve at one later regular time -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}
namespace Sequence
variable {e : ℕ → ℝ} {E D : ℕ → ℝ → ℝ} {m₁ : ℝ → ℝ}
variable {F U V : ℕ → ℝ → ℝ → ℝ} {p : ℕ → ℝ}
variable {J : ℕ → ℝ → ℝ → ℝ} {L : ℝ}
structure Limit (a b C : ℝ) (e : ℕ → ℝ) (E D : ℕ → ℝ → ℝ)
    (m₁ : ℝ → ℝ) (F U J : ℕ → ℝ → ℝ → ℝ) : Prop extends Regime a b C e E D m₁ where
  slab : ∀ n,Slab a b (e n) C (E n) (D n) (F n) (U n) (J n)
variable (z₁ : Limit a b C e E D m₁ F U J)
include z₁

theorem Limit.high_radius (j : Tendsto p atTop (𝓝 s)) (t L : ℝ) :
    Tendsto (fun n => L^2*e n^2+(t-p n)) atTop (𝓝 (t-s)) := by
  simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] using
    ((z₁.high.pow 2).const_mul (L^2)).add ((tendsto_const_nhds (x:=t)).sub j)

theorem Limit.compare_later (j : Tendsto p atTop (𝓝 s)) (y : t∈Icc a b)
    (q : s<t) (l : 1≤L) (v : t-s<1)
    (k : TendstoUniformlyOn (fun n => F n t) f atTop (Icc 0 3))
    (g₁ : Continuous g) (g₂ : Periodic g) (g₃ : ∀ x,HasDerivAt f (g x) x)
    (d₁ : 0<d) :
    ∀ᶠ n in atTop, sq (sample (F n t) (rad (p n) (e n) L t))≤sq g+d := by
  let A := √(t-s)/2
  have a₁ : 0<A := half_pos (Real.sqrt_pos.mpr (sub_pos.mpr q))
  have c := zero_lt_one.trans_le (z₁.cost 0).bound
  have n := z₁.high_radius j t L
  have m := (n.sqrt).eventually (lt_mem_nhds
    (show A<√(t-s) from half_lt_self (Real.sqrt_pos.mpr (sub_pos.mpr q))))
  have r := Metric.tendstoUniformlyOn_iff.mp k (d*A/(8*C)) (by positivity)
  filter_upwards [r,m,n.eventually (gt_mem_nhds v),j.eventually (gt_mem_nhds q)]
    with i u h b₁ l₁
  let H := rad (p i) (e i) L t
  have o := rad_valid l (z₁.cost i).ep b₁.le (right_mem_Icc.mpr l₁.le)
  obtain ⟨w,w₁,_,_,_,_⟩ := (z₁.slab i).slice t y _ o
  rw [w₁]
  have v₁ (x) (p : x∈Icc 0 3) : |w.X x-f x|≤d*A/(8*C) := by
    simpa only [w₁,Real.dist_eq,abs_sub_comm (f x)] using (u x p).le
  apply (compare w g₁ g₂ g₃ v₁).trans
  apply add_le_add_right
  rw [div_le_iff₀ w.hpos,mul_div_cancel₀ _ (by positivity : 8*C≠0)]
  exact mul_le_mul_of_nonneg_left (le_of_lt h) d₁.le

end Sequence
end Evolution
end Recovery

end

/-! ## Removing the initial scale error -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}
namespace Sequence
variable {e : ℕ → ℝ} {E D : ℕ → ℝ → ℝ} {m₁ : ℝ → ℝ}
variable {F U V : ℕ → ℝ → ℝ → ℝ} {p : ℕ → ℝ}
variable {J : ℕ → ℝ → ℝ → ℝ} {L : ℝ}
variable (z₁ : Limit a b C e E D m₁ F U J)
include z₁

theorem Limit.at_start (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s))
    (l : 1≤L) (d₁ : 0<d) (q : 72*C^4/L^2<d^2) :
    ∀ᶠ n in atTop,
      sq (J n (p n))≤sq (sample (F n (p n)) (L*e n))+d := by
  have m : Tendsto (fun n => 288*C^4*L^2*(e n^2*D n (p n)+e n^4)+72*C^4/L^2)
      atTop (𝓝 (72*C^4/L^2)) := by
    simpa using ((((z₁.toRegime.last i j).add (z₁.high.pow 4)).const_mul
      (288*C^4*L^2)).add_const (72*C^4/L^2))
  have n : Tendsto (fun n => L*e n) atTop (𝓝 0) := by simpa using z₁.high.const_mul L
  filter_upwards [m.eventually (gt_mem_nhds q),n.eventually (gt_mem_nhds zero_lt_one),
    j.eventually (Icc_mem_nhds i.1 i.2)] with r v w y
  have k := ((z₁.slab r).initial y l w.le).trans_lt v
  nlinarith only [k,d₁]

theorem Limit.at_end (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s))
    (y : t∈Icc a b) (q : s<t) (l : 1≤L) (v : t-s<1)
    (m : 800*C^3*(m₁ s-m₁ t+1/L^2)<d) :
    ∀ᶠ n in atTop,sq (sample (F n (p n)) (L*e n))≤
      sq (sample (F n t) (rad (p n) (e n) L t))+d := by
  have b := (((z₁.toRegime.energy_limit i j).sub (z₁.uniform.tendsto_at y)).add_const
    (1/L^2)).const_mul (800*C^3)
  filter_upwards [b.eventually (gt_mem_nhds m),
    (z₁.high_radius j t L).eventually (gt_mem_nhds v),
    j.eventually (Icc_mem_nhds i.1 i.2),j.eventually (gt_mem_nhds q)] with r g f h o
  have k := ((z₁.slab r).advance h y o.le l f.le).trans_lt g
  linarith only [(abs_lt.mp k).1]

end Sequence
end Evolution
end Recovery

end

/-! ## Upper semicontinuity at arbitrary interior times by comparison with a later slice -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}
namespace Sequence
variable {e : ℕ → ℝ} {E D : ℕ → ℝ → ℝ} {m₁ : ℝ → ℝ}
variable {F U V : ℕ → ℝ → ℝ → ℝ} {p : ℕ → ℝ}

def Comparison (F : ℕ → ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (t : ℝ) :=
  ∃ f g : ℝ → ℝ,TendstoUniformlyOn (fun n => F n t) f atTop (Icc 0 3) ∧
    Continuous g ∧ Periodic g ∧ (∀ x,HasDerivAt f (g x) x) ∧ sq g=Q t

theorem choose_factor (C : ℝ) (k : 0<d) :
    ∃ L : ℝ,1≤L ∧ 72*C^4/L^2<d^2 ∧ 800*C^3*(1/L^2)<d := by
  have h := tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)
  have z : Tendsto (fun L => 800*C^3*(1/L^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (h.const_div_atTop 1).const_mul (800*C^3)
  exact ((eventually_ge_atTop 1).and (((h.const_div_atTop (72*C^4)).eventually
    (gt_mem_nhds (sq_pos_of_pos k))).and (z.eventually (gt_mem_nhds k)))).exists

theorem reg_pick {W : ℝ → Prop} (h : ∀ᵐ t,t∈Ioo a b → W t)
    (i : s∈Ioo a b) {J : ℝ → Prop} (k : ∀ᶠ t in 𝓝[>] s,J t) :
    ∃ t∈Ioo s b,W t ∧ J t := by
  obtain ⟨y,v,r⟩ := (nhdsGT_basis s).eventually_iff.mp k
  have l := lt_min i.2 v
  by_contra! p
  have m : volume (Ioo s (min b y))≤volume (∅ : Set ℝ) := by
    apply measure_mono_ae
    filter_upwards [h] with x e
    intro d
    have u := lt_min_iff.mp d.2
    exact (p x ⟨d.1,u.1⟩ (e ⟨i.1.trans d.1,u.1⟩) (r ⟨d.1,u.2⟩)).elim
  rw [measure_empty,Real.volume_Ioo] at m
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr l)).not_ge m

variable {J : ℕ → ℝ → ℝ → ℝ} {L : ℝ}
variable (z₁ : Limit a b C e E D m₁ F U J)
include z₁

theorem Limit.upper (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s)) {Q : ℝ → ℝ}
    (q : ContinuousAt Q s) (g : ∀ᵐ t,t∈Ioo a b → Comparison F Q t) (k : 0<d) :
    ∀ᶠ n in atTop,sq (J n (p n))<Q s+d := by
  have m : 0<d/4 := by positivity
  obtain ⟨L,l,v,u⟩ := choose_factor C m
  have y := z₁.cont.continuousAt (Icc_mem_nhds i.1 i.2)
  have r : ContinuousAt (fun t => 800*C^3*(m₁ s-m₁ t+1/L^2)) s := by fun_prop
  have h : ∀ᶠ t in 𝓝[>] s,t-s<1 ∧ Q t<Q s+d/4 ∧
      800*C^3*(m₁ s-m₁ t+1/L^2)<d/4 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    refine ((continuousAt_id.sub continuousAt_const).eventually
      (gt_mem_nhds ?_)).and ((q.eventually (gt_mem_nhds (lt_add_of_pos_right _ m))).and
      (r.eventually (gt_mem_nhds ?_)))
    · simp
    · simpa using u
  obtain ⟨t,z,⟨f,g,e,c,b₁,d₁,e₁⟩,w,x,a₁⟩ := reg_pick g i h
  have o : t∈Icc a b := ⟨(i.1.trans z.1).le,z.2.le⟩
  filter_upwards [z₁.at_start i j l m v,z₁.at_end i j o z.1 l w a₁,
    z₁.compare_later j o z.1 l w e c b₁ d₁ m] with n f₁ f₂ f₃
  linarith only [x,e₁,f₁,f₂,f₃]

end Sequence
end Evolution
end Recovery

end

/-! ## Uniform primitive errors using a single full-period comparison -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}

theorem total_flux (w : Frame 1 ε C d) : total w.r^2≤2*C*d := by
  have c := w.cpos
  have a := local_mass (h:=1) zero_lt_one w.cg w.c0
    (left_mem_Icc.mpr (by norm_num : (0:ℝ)≤0+1))
  have b := a.trans (mul_le_mul_of_nonneg_left (w.mass 0) (by norm_num))
  have v := avg_square zero_lt_one (by positivity : 0<2*C)
    w.cr w.cg w.ca w.c0 w.a0 w.cost b
  simpa only [avg,total,zero_add,div_one] using v.trans
    (mul_le_mul_of_nonneg_left (show avg 1 w.a 0≤d by
      simpa only [avg,total,zero_add,div_one] using w.budget) (by positivity))

theorem primitive_error (w : Frame 1 ε C d) (i : x∈Icc 0 1) :
    |w.X x-w.X 0-prim w.V x|≤2*ε*C+ε*√(2*C*d) := by
  have c := w.cpos
  have p := w.ep
  have r : |∫ s in 0..x,w.R s|≤ε*√(2*C*d) := by
    have f : |∫ s in 0..x,w.R s|≤∫ s in 0..x,|w.R s| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (μ:=volume) (f:=w.R) i.1
    have m : Continuous (fun y => ε*w.r y) := continuous_const.mul w.cr
    apply le_trans (b:=total (fun y => ε*w.r y))
    · exact f.trans ((intervalIntegral.integral_mono_on i.1 (w.cR.abs.intervalIntegrable _ _)
        (m.intervalIntegrable _ _) (fun t _ => w.error t)).trans
        (intervalIntegral.integral_mono_interval le_rfl i.1 i.2
          (Eventually.of_forall (fun t => mul_nonneg p.le (w.r0 t))) (m.intervalIntegrable _ _)))
    rw [total_scale]
    apply mul_le_mul_of_nonneg_left _ p.le
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
      (Real.sqrt_le_sqrt (total_flux w)))
  have t : w.Z=fun y => w.V y+ε*deriv w.B y+w.R y := funext w.tangent
  have a : Continuous (fun y => ε*deriv w.B y) := continuous_const.mul w.cB
  have b : Continuous (fun y => w.V y+ε*deriv w.B y) := w.dV.continuous.add a
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => w.dx y)
    (w.cZ.intervalIntegrable _ _),t,intervalIntegral.integral_add (b.intervalIntegrable _ _)
    (w.cR.intervalIntegrable _ _),intervalIntegral.integral_add (w.dV.continuous.intervalIntegrable _ _)
    (a.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => (w.dB y).hasDerivAt)
      (w.cB.intervalIntegrable _ _),prim,add_sub_right_comm,add_sub_cancel_left]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos p]
  apply add_le_add _ r
  linarith only [mul_le_mul_of_nonneg_left
    (by linarith only [w.bbd x,w.bbd 0,abs_sub (w.B x) (w.B 0)] : |w.B x-w.B 0|≤2*C) p.le]

end Evolution
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Evolution.compare
#print axioms LengthGrowth.LongChords.Recovery.Evolution.sample_contract
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Limit.compare_later
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Limit.at_start
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Limit.at_end
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Limit.upper
#print axioms LengthGrowth.LongChords.Recovery.Evolution.primitive_error

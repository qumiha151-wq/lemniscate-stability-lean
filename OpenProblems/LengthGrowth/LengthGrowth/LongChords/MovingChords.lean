import LengthGrowth.LongChords.SweptAverage

/-! # Integrated chord estimates and endpoint dissipation -/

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
variable {J : ℝ → ℝ → ℝ} {E D : ℝ → ℝ} {L : ℝ}

structure Cost (a b ε C : ℝ) (E D : ℝ → ℝ) : Prop where
  ep : 0<ε
  bound : 1≤C
  nonneg : ∀ t∈Icc a b,0≤D t
  energy : ∀ t∈Icc a b,HasDerivAt E (-D t) t
  diff : ∀ t∈Icc a b,DifferentiableAt ℝ D t
  growth : ∀ t∈Icc a b,ε^2*deriv D t≤C*D t

/-- J is the corresponding component of the stress divided by its squared
norm and multiplied by the rescaled bending mass. -/
structure Slab (a b ε C : ℝ) (E D : ℝ → ℝ) (F U J : ℝ → ℝ → ℝ) : Prop where
  cost : Cost a b ε C E D
  flow : ∃ I : Set ℝ,Icc a b ⊆ I ∧ Family I F U
  slice : ∀ t∈Icc a b,∀ h∈Icc ε 1,∃ w : Frame h ε C (C*(D t+ε^2)),
    F t=w.X ∧ U t=w.speed ∧ J t=w.V ∧ Periodic w.q ∧ Periodic w.speed

theorem Cost.last (z : Cost a b ε C E D) (i : t∈Icc a b)
    (j : a≤t-ε^2/C) : ε^2*D t≤2*C*(E (t-ε^2/C)-E t) := by
  have v := zero_lt_one.trans_le z.bound
  have k : Icc (t-ε^2/C) t ⊆ Icc a b := Icc_subset_Icc j i.2
  exact PhaseLimit.endpoint_dissipation E D (sub_le_self _ (by positivity)) v
    (by field_simp;ring) (fun _ y => z.energy _ (k y)) (fun _ y => z.diff _ (k y))
    (fun _ y => z.nonneg _ (k y)) (fun _ y => z.growth _ (k y))

def rad (s ε L : ℝ) (t : ℝ) := √(L^2*ε^2+(t-s))

theorem rad_cont (s ε L : ℝ) : Continuous (rad s ε L) :=
  (continuous_const.add (continuous_id.sub continuous_const)).sqrt

theorem rad_prime (l : 0<L^2*ε^2+(t-s)) :
    HasDerivAt (rad s ε L) (1/(2*rad s ε L t)) t :=
  (((hasDerivAt_id' t).sub_const s).const_add (L^2*ε^2)).sqrt l.ne'

theorem rad_start (l : 1≤L) (p : 0<ε) : rad s ε L s=L*ε := by
  have := zero_lt_one.trans_le l
  rw [rad,sub_self,add_zero,←mul_pow,Real.sqrt_sq (by positivity)]

theorem rad_valid (l : 1≤L) (p : 0<ε) (r : L^2*ε^2+(t-s)≤1)
    (i : x∈Icc s t) : rad s ε L x∈Icc ε 1 := by
  have := zero_lt_one.trans_le l
  refine ⟨?_,Real.sqrt_le_one.mpr (by linarith only [r,i.2])⟩
  apply le_trans (b:=rad s ε L s)
  · rw [rad_start l p]
    linarith only [mul_le_mul_of_nonneg_right l p.le]
  exact Real.sqrt_le_sqrt (by linarith only [i.1])

end Evolution
end Recovery

end

/-! ## The actual time interval estimate for the expanding observation window -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}
variable {J : ℝ → ℝ → ℝ} {E D : ℝ → ℝ} {L : ℝ}
variable (w₁ : Slab a b ε C E D F U J)
include w₁

theorem Slab.advance (i : s∈Icc a b) (j : t∈Icc a b) (k : s≤t) (l : 1≤L)
    (r : L^2*ε^2+(t-s)≤1) :
    |sq (sample (F t) (rad s ε L t))-sq (sample (F s) (L*ε))|≤
      800*C^3*(E s-E t+1/L^2) := by
  obtain ⟨I,m,fam⟩ := w₁.flow
  have p := w₁.cost.ep
  have c := zero_lt_one.trans_le w₁.cost.bound
  have ll := zero_lt_one.trans_le l
  have v : Icc s t ⊆ Icc a b := Icc_subset_Icc i.1 j.2
  let W := I ∩ {x : ℝ | 0<L^2*ε^2+(x-s)}
  have fam₁ : Family W F U := ⟨fam.joint,fam.jointU,
    fam.domain.inter (isOpen_lt continuous_const (by fun_prop)),fun _ z => fam.material _ z.1⟩
  have g (x) (y : x∈Icc s t) : x∈W :=
    ⟨m (v y),add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.mpr y.1)⟩
  have h (x) (y : x∈Icc s t) := fam₁.hasDerivAt (g x y) (rad_cont s ε L)
    (fun _ z => Real.sqrt_pos.mpr z.2) (fun _ z => rad_prime z.2)
  rw [←rad_start (s:=s) l p]
  apply PhaseLimit.moving_radius_bound (observation F (rad s ε L)) E D k ll p
    (by positivity) (fun x y => w₁.cost.energy x (v y)) (fun x y => (h x y).differentiableAt)
  intro x y
  have n := w₁.cost.nonneg _ (v y)
  have o := rad_valid l p r y
  obtain ⟨w,x₁,x₂,_,q,u⟩ := w₁.slice x (v y) _ o
  have a : (rad s ε L x)^4=(L^2*ε^2+(x-s))^2 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,rad,Real.sq_sqrt (show 0<L^2*ε^2+(x-s) from (g x y).2).le]
  have b : ε^2≤ε^2/(rad s ε L x)^4 :=
    le_div_self (sq_nonneg _) (pow_pos (p.trans_le o.1) 4)
      (pow_le_one₀ (p.trans_le o.1).le o.2)
  rw [(h x y).deriv,work_frame w x₁ x₂ rfl,←a]
  apply le_trans (w.move_bound q u)
  have e := mul_le_mul_of_nonneg_left b c.le
  have z := mul_le_mul_of_nonneg_right w₁.cost.bound
    (show 0≤ε^2/(rad s ε L x)^4 by positivity)
  apply le_trans (b:=400*C^2*(C*(D x+ε^2/(rad s ε L x)^4)+C*(ε^2/(rad s ε L x)^4)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [e,z]
  linarith only [show 0≤C^3*D x by positivity]

end Evolution
end Recovery

end

/-! ## Comparing the initial observation with the squared norm of the stress variable -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Evolution
variable {F U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {I : Set ℝ}

theorem total_cauchy (j : Continuous f) : total f^2≤total (fun y => f y^2) := by
  have m := avg_square (h:=1) zero_lt_one zero_lt_one j (continuous_const (y:=1))
    (show Continuous (fun y => f y^2) from j.pow 2) (fun _ => zero_le_one)
    (fun _ => sq_nonneg _) (fun _ => by simp) (avg_const zero_lt_one 1 0).le
  simpa only [avg,total,zero_add,div_one,one_mul] using m

theorem initial (w : Frame h ε C d) :
    (sq w.P-sq w.V)^2≤9*C^2*h^2*(32*C*d+8*C^2*(ε^2/h^4)) := by
  have v : Continuous (fun x => w.V x^2) := w.dV.continuous.pow 2
  have q : Continuous (fun x => w.P x^2) := w.cP.pow 2
  have u : Continuous (fun x => w.P x^2-w.V x^2) := q.sub v
  unfold sq
  rw [←total_diff q v]
  apply le_trans (total_cauchy u)
  apply le_trans (b:=9*C^2*h^2*total (fun x => w.rangeCost x^2)) _
    (mul_le_mul_of_nonneg_left w.range_budget (by positivity))
  rw [←total_scale]
  apply total_mon (u.pow 2) (continuous_const.mul (w.cRange.pow 2))
  intro x
  have b : |w.P x+w.V x|≤3*C := by
    linarith only [abs_add_le (w.P x) (w.V x),w.p_abs x,w.vbd x]
  have e := mul_le_mul (w.p_close x) b (abs_nonneg _)
    (mul_nonneg w.hpos.le (w.range_pos x))
  rw [←abs_mul,mul_comm (w.P x-w.V x),←sq_sub_sq] at e
  simp only [Pi.pow_apply,Pi.mul_apply]
  have m := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at m
  linarith only [m]
variable {J : ℝ → ℝ → ℝ} {E D : ℝ → ℝ} {L : ℝ}
variable (w₁ : Slab a b ε C E D F U J)
include w₁

theorem Slab.initial (i : s∈Icc a b) (l : 1≤L) (o : L*ε≤1) :
    (sq (sample (F s) (L*ε))-sq (J s))^2 ≤
      288*C^4*L^2*(ε^2*D s+ε^4)+72*C^4/L^2 := by
  have p := w₁.cost.ep
  have ll := zero_lt_one.trans_le l
  have m := mul_le_mul_of_nonneg_right l p.le
  obtain ⟨w,f,_,j,_,_⟩ := w₁.slice _ i _ (show L*ε∈Icc ε 1 by exact ⟨by simpa using m,o⟩)
  rw [f,j]
  apply (Recovery.Evolution.initial w).trans_eq
  field_simp
  ring

end Evolution
end Recovery

end

/-! ## Endpoint dissipation vanishes along every converging sequence of interior times -/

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

structure Regime (a b C : ℝ) (e : ℕ → ℝ) (E D : ℕ → ℝ → ℝ) (m₁ : ℝ → ℝ) : Prop where
  cost : ∀ n,Cost a b (e n) C (E n) (D n)
  high : Tendsto e atTop (𝓝 0)
  uniform : TendstoUniformlyOn E m₁ atTop (Icc a b)
  cont : ContinuousOn m₁ (Icc a b)

variable (w : Regime a b C e E D m₁)
include w

theorem Regime.energy_limit (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s)) :
    Tendsto (fun n => E n (p n)) atTop (𝓝 (m₁ s)) :=
  w.uniform.tendsto_comp (w.cont _ (Ioo_subset_Icc_self i))
    (tendsto_nhdsWithin_iff.mpr ⟨j,j.eventually (Icc_mem_nhds i.1 i.2)⟩)

theorem Regime.last (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s)) :
    Tendsto (fun n => e n^2*D n (p n)) atTop (𝓝 0) := by
  have v : Tendsto (fun n => p n-e n^2/C) atTop (𝓝 s) := by
    simpa using j.sub ((w.high.pow 2).div_const C)
  have a₁ := w.energy_limit i v
  have a₂ := w.energy_limit i j
  have l : Tendsto (fun n => 2*C*(E n (p n-e n^2/C)-E n (p n))) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (a₁.sub a₂).const_mul (2*C)
  have r := j.eventually (Icc_mem_nhds i.1 i.2)
  apply squeeze_zero' _ _ l
  · filter_upwards [r] with n u
    exact mul_nonneg (sq_nonneg _) ((w.cost n).nonneg _ u)
  filter_upwards [r,v.eventually (Icc_mem_nhds i.1 i.2)] with n u h
  exact (w.cost n).last u h.1

theorem Regime.small (i : s∈Ioo a b) (j : Tendsto p atTop (𝓝 s)) :
    Tendsto (fun n => e n^2*(D n (p n)+e n^2)) atTop (𝓝 0) := by
  simpa only [mul_add,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] using
    (w.last i j).add ((w.high.pow 2).mul (w.high.pow 2))

end Sequence
end Evolution
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Evolution.Cost.last
#print axioms LengthGrowth.LongChords.Recovery.Evolution.rad_valid
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Slab.advance
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Slab.initial
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Regime.last
#print axioms LengthGrowth.LongChords.Recovery.Evolution.Sequence.Regime.small

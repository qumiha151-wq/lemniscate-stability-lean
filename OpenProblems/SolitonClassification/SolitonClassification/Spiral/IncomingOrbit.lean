import SolitonClassification.Spiral.FastDeparture
import SolitonClassification.FrozenStress

/-! # A complete frozen orbit approached exponentially in the past -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray.Jet
variable {δ : ℝ} {y : ℝ → Jet} {z : Jet}

open Ray (fade_pos fade_le fade_power)
namespace Arc
variable (w : Arc L A q K)

def tail (t : ℝ) :=
  15*q*Real.exp (t/4) + w.loss w.R + 5*w.error + 32*|w.b| + |t|/w.R^4

theorem tail_at (i : r ∈ Icc L w.R) (h : w.station t = r^3) :
    w.budget r ≤ w.tail t ∧ w.bound r + |t|/w.R^4 ≤ w.tail t := by
  have a := w.box.height
  have l := w.box.one
  have v := w.pos
  have y : w.R*(r^3-w.R^3)=t := by
    rw [← h,station,add_sub_cancel_left]
    field_simp
  have b := w.bound_at i
  have f := w.fade_at i
  rw [y] at b f
  have p : 0 ≤ w.loss w.R := add_nonneg
    (mul_nonneg w.error0 (by positivity))
    (mul_nonneg (by positivity) (Real.log_nonneg w.rn))
  have e := mul_le_mul_of_nonneg_left (fade_le (zero_le_one.trans l) i.1) w.error0
  have s : slow r ≤ 1 := by
    unfold slow
    exact div_le_self zero_le_one (one_le_pow₀ (l.trans i.1))
  unfold tail budget
  constructor
  · linarith only [e,p,mul_le_mul_of_nonneg_left f a.le,
      mul_le_mul_of_nonneg_left s (abs_nonneg w.b),mul_pos a (Real.exp_pos (t/4)),
      show 0≤|t|/w.R^4 by positivity]
  · linarith only [b,w.error0,abs_nonneg w.b]

theorem div_bound {v : ℝ} (i : r ∈ Icc L w.R) (h : w.station t=r^3)
    (m : ℕ) (j : (v/r^m)^2 ≤ (jet w.x r).E) : |v/w.R^m| ≤ w.tail t := by
  have p := w.box.one.trans i.1
  have c := (w.coordinate i j).trans (w.tail_at i h).1
  have y := w.pos
  rw [abs_div,abs_of_pos (by positivity : 0<r^m)] at c
  rw [abs_div,abs_of_pos (by positivity : 0<w.R^m)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (pow_le_pow_left₀ (zero_le_one.trans p) i.2 m)).trans c

theorem G_bound (i : r ∈ Icc L w.R) (h : w.station t=r^3) :
    |G w.x (r^3)/w.R^3 - 1| ≤ w.tail t := by
  have p := w.box.one.trans i.1
  have k := w.pos
  have a := w.axial i
  change |G w.x (r^3)/r^3-1| ≤ w.bound r at a
  have f : |(G w.x (r^3)-r^3)/w.R^3| ≤ w.bound r := by
    rw [abs_div,abs_of_pos (by positivity : 0<w.R^3)]
    rw [← show (G w.x (r^3)-r^3)/r^3 = G w.x (r^3)/r^3-1 by
      rw [sub_div,div_self (by positivity)],abs_div,abs_of_pos (show 0<r^3 by positivity)] at a
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (pow_le_pow_left₀ (zero_le_one.trans p) i.2 3)).trans a
  have e : G w.x (r^3)/w.R^3-1 = (G w.x (r^3)-r^3)/w.R^3 + t/w.R^4 := by
    rw [←h,station]
    field_simp
    ring
  rw [e]
  have u : |t/w.R^4|=|t|/w.R^4 := by rw [abs_div,abs_of_pos (show 0<w.R^4 by positivity)]
  exact (abs_add_le _ _).trans ((add_le_add f u.le).trans (w.tail_at i h).2)

end Arc

end

/-! ## An exponential envelope on the full negative fast half-line -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

def axis : Vector4 := ![0,0,0,1]

theorem Arc.tail_norm (w : Arc L A q K) (u : L^3 ≤ w.station t) (n : t≤0) :
    ‖w.zoom t-axis‖ ≤ w.tail t := by
  have a := w.pos
  have j : w.station t ≤ w.R^3 := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg n a.le)
  obtain ⟨r,i,h⟩ := intermediate_value_Icc w.order
    (show ContinuousOn (fun r : ℝ => r^3) (Icc L w.R) by fun_prop) ⟨u,j⟩
  change r^3=w.station t at h
  have k : |w.x.k (r^3)/w.R|≤ w.tail t := by
    simpa only [pow_one] using w.div_bound (v:=w.x.k (r^3)) i h.symm 1
      (by simpa only [pow_one] using (show (w.x.k (r^3)/r)^2 ≤ _ from (jet w.x r).parts.1))
  rw [pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans k)]
  intro l
  fin_cases l <;> simp [zoom,axis,←h,neg_div]
  · simpa [abs_div] using k
  · simpa [abs_div] using w.div_bound i h.symm 2 (jet w.x r).parts.2.1
  · simpa [abs_div] using w.div_bound i h.symm 3 (jet w.x r).parts.2.2
  · exact w.G_bound i h.symm

namespace Far
variable (e : Far z B)
include e

theorem late (t : ℝ) : ∀ᶠ n in atTop, L^3 ≤ (z n).station t := by
  filter_upwards [(e.power (i:=3) (by decide)).eventually (eventually_ge_atTop (L^3+1)),
    (e.large.const_div_atTop t).eventually_const_lt (by norm_num : (-1:ℝ)<0)] with n a k
  unfold Arc.station
  linarith only [a,k]

theorem tail_limit (t : ℝ) :
    Tendsto (fun n => (z n).tail t) atTop (𝓝 (15*q*Real.exp (t/4))) := by
  simpa [Arc.tail] using ((((e.loss_zero.const_add (15*q*Real.exp (t/4))).add
    (e.error_zero.const_mul 5)).add (e.speed_zero.abs.const_mul 32)).add
      ((e.power (i:=4) (by decide)).const_div_atTop |t|))

end Far

theorem Match.cone (e : Match z B p) (n : t≤0) :
    ‖ice p t-axis‖ ≤ 15*q*Real.exp (t/4) :=
  le_of_tendsto_of_tendsto ((e.value t).sub_const axis).norm (e.toFar.tail_limit t)
    ((e.toFar.late t).mono fun j h => (z j).tail_norm h n)

end

/-! ## The complete limiting orbit and its incoming condition at minus infinity -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

variable {v : Vector4}

structure Calm (p : Vector4) : Prop where
  back : Tendsto (ice p) atBot (𝓝 axis)
  small : ∀ t ≤ 0, ‖ice p t-axis‖ ≤ 1/10^8

structure Inlet (q : ℝ) (p : Vector4) : Prop extends Calm p where
  pos : 0<q
  section_value : (originJet (ice p 0)).u=q

theorem Match.inlet (e : Match z B p) : Inlet q p := by
  have g := (z 0).box
  refine ⟨⟨?_,?_⟩,g.height,e.section_value⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have v : Tendsto (fun t : ℝ => t/4) atBot atBot :=
      tendsto_id.atBot_div_const (by norm_num)
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      ((eventually_le_atBot 0).mono fun _ h => e.cone h)
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp v).const_mul (15*q)
  · intro t ht
    have k := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ht
      (show (0:ℝ)≤4 by norm_num))
    linarith only [e.cone ht,g.small,mul_le_mul_of_nonneg_left k g.height.le]

theorem axis_eq : ice axis = fun _ => axis := by
  symm
  apply unique _ rfl
  intro t
  have e : driven 0 0 axis=0 := by funext i; fin_cases i <;> simp [driven,axis]
  rw [e]
  exact hasDerivAt_const _ _

theorem axis_calm : Calm axis := by
  constructor
  · rw [axis_eq]
    exact tendsto_const_nhds
  · intro t _
    rw [axis_eq]
    simp

theorem ice_k (p : Vector4) (t : ℝ) :
    HasDerivAt (fun s => ice p s 0) (ice p t 1) t :=
  hasDerivAt_pi.mp (travel_d 0 0 p t) 0

theorem ice_v (p : Vector4) (t : ℝ) :
    HasDerivAt (fun s => ice p s 1) (-(ice p t 0)^3/2 - ice p t 2) t :=
  hasDerivAt_pi.mp (travel_d 0 0 p t) 1

theorem ice_p (p : Vector4) (t : ℝ) :
    HasDerivAt (fun s => ice p s 2) (-ice p t 0 * ice p t 3) t := by
  apply (hasDerivAt_pi.mp (travel_d 0 0 p t) 2).congr_deriv
  simp [driven,ice]

theorem ice_q (p : Vector4) (t : ℝ) :
    HasDerivAt (fun s => ice p s 3) (ice p t 0 * ice p t 2) t := by
  apply (hasDerivAt_pi.mp (travel_d 0 0 p t) 3).congr_deriv
  simp [driven,ice]

end

/-! ## Unit support circle and elementary bounds on the incoming half-line -/

section
open RadialTurns
variable {a b L t r s l h d c : ℝ} {u : PeriodicSupportProfile a b L}

variable {T A K ε m σ τ : ℝ} {x : PeriodicSupportProfile 1 b 0}

open Ray (Jet rate slow fade)
variable {q R : ℝ}

open Ray (fade_pos fade_le)
open Ray.Jet
variable {B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}

variable {v : Vector4}

namespace Calm
variable (e : Calm p)
include e

theorem unit (t : ℝ) : ice p t 2 ^ 2 + ice p t 3 ^ 2 = 1 := by
  let r (s : ℝ) := ice p s 2 ^ 2 + ice p s 3 ^ 2
  have d (s : ℝ) : HasDerivAt r 0 s := by
    apply (((ice_p p s).pow 2).add ((ice_q p s).pow 2)).congr_deriv
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have c : Tendsto r atBot (𝓝 1) := by
    have h := tendsto_pi_nhds.mp e.back
    simpa [r,axis] using ((h 2).pow 2).add ((h 3).pow 2)
  have k : Tendsto r atBot (𝓝 (r t)) := by
    apply tendsto_const_nhds.congr
    exact fun s => is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
      (fun u => (d u).deriv) t s
  exact tendsto_nhds_unique k c

theorem bounds (n : t≤0) : |ice p t 0| ≤ 1/10^8 ∧ |ice p t 1| ≤ 1/10^8 ∧
    |ice p t 2| ≤ 1/10^8 ∧ |ice p t 3-1| ≤ 1/10^8 := by
  have h (i : Fin 4) := (norm_le_pi_norm (ice p t-axis) i).trans (e.small t n)
  simpa [axis] using And.intro (h 0) (And.intro (h 1) (And.intro (h 2) (h 3)))

theorem vertical (n : t≤0) : 1/2 ≤ ice p t 3 := by
  linarith only [(abs_le.mp (e.bounds n).2.2.2).1]

theorem difference (g : Calm v) (n : t≤0) :
    |ice p t 3-ice v t 3| ≤ |ice p t 2-ice v t 2| := by
  have f : |ice p t 2+ice v t 2| ≤ 1 :=
    (abs_add_le _ _).trans (by linarith only [(e.bounds n).2.2.1,(g.bounds n).2.2.1])
  have a : 1 ≤ |ice p t 3+ice v t 3| :=
    le_trans (by linarith only [e.vertical n,g.vertical n]) (le_abs_self _)
  have u : (ice p t 3-ice v t 3)*(ice p t 3+ice v t 3) =
      -((ice p t 2-ice v t 2)*(ice p t 2+ice v t 2)) := by
    linear_combination e.unit t - g.unit t
  have m := congrArg abs u
  rw [abs_mul,abs_neg,abs_mul] at m
  exact (le_mul_of_one_le_right (abs_nonneg _) a).trans
    (m.le.trans (mul_le_of_le_one_right (abs_nonneg _) f))

def orbit : FrozenStress.Orbit where
  k t := ice p t 0
  v t := ice p t 1
  p t := ice p t 2
  q t := ice p t 3
  dk := ice_k p
  dv := ice_v p
  dp := ice_p p
  dq := ice_q p
  unit := e.unit

end Calm

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Arc.tail_at
#print axioms ClosedSimilarity.Limits.Spiral.Arc.G_bound
#print axioms ClosedSimilarity.Limits.Spiral.Arc.tail_norm
#print axioms ClosedSimilarity.Limits.Spiral.Match.cone
#print axioms ClosedSimilarity.Limits.Spiral.Match.inlet
#print axioms ClosedSimilarity.Limits.Spiral.axis_calm
#print axioms ClosedSimilarity.Limits.Spiral.Calm.unit
#print axioms ClosedSimilarity.Limits.Spiral.Calm.difference

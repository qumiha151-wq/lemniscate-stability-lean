import Migration.Carrier.WaveFlow.CoupledBranch

/-! # A periodic solution of the coupled phase system with its terminal mean retained -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Auxiliary

variable {F G : Waves} {H : Data}

def num (z p v : ℝ) := 2*v + z*v^2 - 2*p^2 - z*p^4

theorem numer_value (p v : Waves) (t x z : ℝ) :
    view t x (numer z p v) = num z (view t x p) (view t x v) := by
  simp only [numer,num,map_add,map_sub,Graph.sc_view,view_times]
  ring

theorem slope_value (z : ℝ) (F : Waves) (x : ℝ) (ht : 0≤t) :
    view t x (slope z F) = jet 1 t x (path z F) := Law.view_shape _ _ _ _ _ _ ht

theorem second_value (z : ℝ) (F : Waves) (x : ℝ) (ht : 0≤t) :
    view t x (second z F) = jet 2 t x (path z F) := Law.view_shape _ _ _ _ _ _ ht

namespace balanced

theorem first (h : balanced z H) (x : ℝ) (ht : 0≤t) :
    let p := jet 1 t x (path z H.1)
    let q := jet 2 t x (path z H.1)
    let v := view t x (density H.2)
    (1+z*p^2)^2 * view t x H.1 = num z p v * q := by
  have e := congrArg (view t x) h.1
  simp only [vertical,map_add,map_sub,view_times,view_plusOne,Graph.sc_view,numer_value,
    slope_value _ _ _ ht,second_value _ _ _ ht] at e
  dsimp only
  linear_combination e

theorem second_eq (h : balanced z H) (x : ℝ) (ht : 0≤t) :
    let p := jet 1 t x (path z H.1)
    let q := jet 2 t x (path z H.1)
    let v := view t x (density H.2)
    let vx := jet 1 t x (density H.2)
    (1+z*p^2)^3 * view t x H.2 =
      z * num z p v * (1+z*p^2) * vx - 2*(1+z*v)^3*p*q := by
  have e := congrArg (view t x) h.2
  simp only [current,map_add,map_sub,view_times,view_plusOne,Graph.sc_view,numer_value,
    slope_value _ _ _ ht,second_value _ _ _ ht,gradient_value] at e
  dsimp only
  linear_combination e

end balanced

/-- The physical coefficient B is written in the original, unscaled variables. -/
def factorB (p v : ℝ) := ((1+v)^2/(1+p^2)^2 - 1)/2
def fluxB (p q v vx : ℝ) :=
  (1+v)^2*vx/(1+p^2)^2 - 2*(1+v)^3*p*q/(1+p^2)^3

theorem factorB_deriv {p v : ℝ → ℝ} {q w : ℝ}
    (h : HasDerivAt p q x) (k : HasDerivAt v w x) :
    (1+v x) * deriv (fun y => factorB (p y) (v y)) x = fluxB (p x) q (v x) w := by
  have e := ((k.const_add 1).pow 2).div (((h.pow 2).const_add 1).pow 2)
    (by simp only [Pi.pow_apply]; positivity)
  unfold factorB fluxB
  erw [((e.sub_const 1).div_const 2).deriv]
  norm_num
  field_simp

theorem recover_speed {p q v h : ℝ} (e : (1+a^2*p^2)^2 * h = num (a^2) p v * q) :
    a * (a^2*h - (-1)*q) = (1+2*factorB (a*p) (a^2*v))*(a*q) := by
  rw [factorB,mul_pow a p]
  apply mul_left_cancel₀ (by positivity : (1+a^2*p^2)^2 ≠ 0)
  rw [mul_left_comm,mul_sub,mul_left_comm _ (a^2),e,num]
  field_simp
  ring

theorem recover_flux {p q v vx g : ℝ}
    (e : (1+a^2*p^2)^3 * g =
      a^2 * num (a^2) p v * (1+a^2*p^2) * vx - 2*(1+a^2*v)^3*p*q) :
    fluxB (a*p) (a*q) (a^2*v) (a^2*vx) = a^2*(vx+g) := by
  rw [fluxB,mul_pow a p]
  apply mul_left_cancel₀ (by positivity : (1+a^2*p^2)^3 ≠ 0)
  rw [mul_left_comm ((1+a^2*p^2)^3) (a^2),mul_add _ vx g,e,num]
  field_simp
  ring

end Auxiliary

end

/-! ## The coupled phase equations in the original negative time -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Auxiliary

variable {F G : Waves} {H : Data}

def pulse (a : ℝ) (H : Data) := a • path (a^2) H.1
def fraction (a : ℝ) (H : Data) := a^2 • density H.2

def P (a : ℝ) (H : Data) (r x : ℝ) := view (-r) x (pulse a H)
def V (a : ℝ) (H : Data) (r x : ℝ) := view (-r) x (fraction a H)
def B (a : ℝ) (H : Data) (r x : ℝ) := factorB (deriv (P a H r) x) (V a H r x)
def J (a : ℝ) (H : Data) (r x : ℝ) := (1+V a H r x) * deriv (B a H r) x

theorem pulse_deriv (a : ℝ) (H : Data) (r x : ℝ) :
    HasDerivAt (P a H r) (a * jet 1 (-r) x (path (a^2) H.1)) x := by
  unfold P pulse
  simp only [Graph.sc_view]
  exact (jet_deriv 0 _ _ _).const_mul _

theorem slope_deriv (a : ℝ) (H : Data) (r x : ℝ) :
    HasDerivAt (deriv (P a H r)) (a * jet 2 (-r) x (path (a^2) H.1)) x := by
  rw [show deriv (P a H r) = fun y => a * jet 1 (-r) y (path (a^2) H.1) from
    funext fun y => (pulse_deriv a H r y).deriv]
  exact (jet_deriv 1 _ _ _).const_mul _

theorem fraction_deriv (a : ℝ) (H : Data) (r x : ℝ) :
    HasDerivAt (V a H r) (a^2 * jet 1 (-r) x (density H.2)) x := by
  unfold V fraction
  simp only [Graph.sc_view]
  exact (jet_deriv 0 _ _ _).const_mul _

theorem coefficient (a : ℝ) (H : Data) (r x : ℝ) :
    1 + 2 * B a H r x = (1+V a H r x)^2 / (1+(deriv (P a H r) x)^2)^2 := by
  unfold B factorB
  ring

theorem balanced.vertical_time (e : balanced (a^2) H) (hr : r<0) (x : ℝ) :
    HasDerivAt (fun s => P a H s x)
      (-(1+2*B a H r x) * deriv (deriv (P a H r)) x) r := by
  have k := neg_pos.mpr hr
  have d := Law.heat.profile_time (by decide) (a^2) H.1 0 x k
  rw [(slope_deriv a H r x).deriv]
  unfold P pulse
  simp only [Graph.sc_view]
  apply (((d.const_mul a).comp r (hasDerivAt_id' r).neg)).congr_deriv
  rw [B,(pulse_deriv ..).deriv,V,fraction,Graph.sc_view,
    show Law.heat.sign = -1 by rfl,show 0+Law.heat.order = 2 by rfl,
    ←show view (-r) x H.1 = jet 0 (-r) x H.1 from rfl]
  erw [recover_speed (e.first x k.le)]
  ring

theorem balanced.current_eq (e : balanced (a^2) H) (hr : r≤0) (x : ℝ) :
    J a H r x = a^2 * (jet 1 (-r) x (density H.2) + view (-r) x H.2) := by
  unfold J B
  rw [factorB_deriv (slope_deriv a H r x) (fraction_deriv a H r x),
    (pulse_deriv a H r x).deriv,V,fraction,Graph.sc_view]
  exact recover_flux (e.second_eq x (neg_nonneg.mpr hr))

theorem balanced.density_time (e : balanced (a^2) H) (hr : r<0) (x : ℝ) :
    HasDerivAt (fun s => V a H s x) (deriv (J a H r) x) r := by
  have d := Auxiliary.density_time H.2 0 x (neg_pos.mpr hr)
  unfold V fraction
  simp only [Graph.sc_view]
  apply (((d.const_mul (a^2)).comp r (hasDerivAt_id' r).neg)).congr_deriv
  have b : HasDerivAt (J a H r)
      (a^2 * (jet 2 (-r) x (density H.2) + jet 1 (-r) x H.2)) x := by
    rw [show J a H r = _ from funext (e.current_eq hr.le)]
    exact ((jet_deriv 1 _ _ _).add (jet_deriv 0 _ _ _)).const_mul _
  rw [b.deriv]
  norm_num
  ring

end Auxiliary

end

/-! ## Terminal data, decay and zero mass of the periodic cell -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Auxiliary

variable {F G : Waves} {H : Data}

def offset (F : Waves) := view 0 0 (Law.heat.run F)

theorem initial_avg : Drift.avg (2*π) initialShape = 0 := by
  apply Eq.trans _ (Drift.avg_const cycle_pos 0)
  apply Drift.avg_flux (flux:=fun y => Real.sin y - Real.sin (2*y)/2)
    (by unfold initialShape; fun_prop) continuous_const
  · intro x
    apply ((Real.hasDerivAt_sin x).sub (((hasDerivAt_id' x).const_mul 2).sin.div_const 2)).congr_deriv
    unfold initialShape
    ring
  rw [Real.sin_two_mul (2*π)]
  simp

theorem terminal (a : ℝ) (H : Data) (x : ℝ) :
    P a H 0 x = a * initialShape x + a^3 * offset H.1 := by
  rw [P,neg_zero,pulse,Graph.sc_view,path,Law.profile_start,offset]
  ring

theorem terminal_mean (a : ℝ) (H : Data) :
    Drift.avg (2*π) (P a H 0) = a^3 * offset H.1 := by
  rw [show P a H 0 = _ from funext (terminal a H)]
  have d : Continuous (fun x => a * initialShape x) := by unfold initialShape; fun_prop
  rw [Drift.avg_add _ d continuous_const,Drift.avg_smul,initial_avg,
    Drift.avg_const cycle_pos,mul_zero,zero_add]

theorem zero_mass (a : ℝ) (H : Data) (r : ℝ) :
    Drift.avg (2*π) (V a H r) = 0 := by
  have h : V a H r = fun y => (-a^2) * jet 1 (-r) y (Law.reverse.run H.2) := by
    funext x
    rw [V,fraction,Graph.sc_view,view,density_space,zero_add]
    ring
  rw [h,Drift.avg_smul,mean_jet_zero (by decide : 0<1),mul_zero]

theorem decay (u : Waves) (x : ℝ) (j : ℕ) :
    Tendsto (fun r => jet j (-r) x u) atBot (𝓝 0) :=
  (jet_limit u j x).comp tendsto_neg_atBot_atTop

theorem B_decay (a : ℝ) (H : Data) (x : ℝ) :
    Tendsto (fun r => B a H r x) atBot (𝓝 0) := by
  have e : (fun r => B a H r x) = fun r =>
      factorB (jet 1 (-r) x (pulse a H)) (view (-r) x (fraction a H)) := by
    funext r
    unfold B V P
    rw [(jet_deriv 0 (-r) x (pulse a H)).deriv]
  rw [e]
  have i := decay (pulse a H) x 1
  have d := decay (fraction a H) x 0
  have k := ((((d.const_add 1).pow 2).div ((i.pow 2).const_add 1 |>.pow 2)
    (by norm_num)).sub_const 1).div_const 2
  simpa only [Pi.div_apply,factorB,view,zero_pow (by decide : 2≠0),add_zero,one_pow,div_one,
    sub_self,zero_div] using k

/-- Full data for the leading auxiliary problem (4.4). -/
structure Cell (a : ℝ) (H : Data) : Prop where
  law : balanced (a^2) H
  height : ∀ r, r<0 → ∀ x, HasDerivAt (fun s => P a H s x)
    (-(1+2*B a H r x) * deriv (deriv (P a H r)) x) r
  mass : ∀ r, r<0 → ∀ x, HasDerivAt (fun s => V a H s x) (deriv (J a H r) x) r
  trace : ∀ x, P a H 0 x - Drift.avg (2*π) (P a H 0) = a*initialShape x
  zero : ∀ r, Drift.avg (2*π) (V a H r) = 0
  periodic : ∀ r, Function.Periodic (P a H r) (2*π) ∧ Function.Periodic (V a H r) (2*π)
  past : ∀ x, Tendsto (fun r => P a H r x) atBot (𝓝 0) ∧
    Tendsto (fun r => V a H r x) atBot (𝓝 0) ∧ Tendsto (fun r => B a H r x) atBot (𝓝 0)

theorem balanced.cell (h : balanced (a^2) H) : Cell a H where
  law := h
  height _ hr := h.vertical_time hr
  mass _ hr := h.density_time hr
  trace x := by rw [terminal,terminal_mean,add_sub_cancel_right]
  zero := zero_mass a H
  periodic r := ⟨jet_period 0 _ _,jet_period 0 _ _⟩
  past x := ⟨decay _ _ 0,decay _ _ 0,B_decay ..⟩

theorem small_data :
    ∃ K : ℝ → Data, K 0 = balance 0 0 ∧ ContDiffAt ℝ ω K 0 ∧
      ∃ δ : ℝ, 0<δ ∧ ∀ a : ℝ, |a|≤δ → ContDiffAt ℝ ω K (a^2) ∧ Cell a (K (a^2)) := by
  obtain ⟨K,h,d,e⟩ := branch
  obtain ⟨δ,p,f⟩ := uniform_square ((d.eventually (by simp)).and e)
  exact ⟨K,h,d,δ,p,fun a ha => ⟨(f a ha).1,(f a ha).2.cell⟩⟩

end Auxiliary

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.balanced.first
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.balanced.second_eq
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.factorB_deriv
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.recover_speed
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.recover_flux
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.coefficient
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.balanced.vertical_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.balanced.density_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.small_data
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.terminal_mean
#print axioms MigrationGeometry.Carrier.WaveFlow.Auxiliary.zero_mass

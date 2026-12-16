import Migration.Focus.Frame
import Migration.Focus.Uniform

/-! Quadratic estimates, polarization and the normal spectral gap. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real

theorem split_parity {f : ℝ → ℝ} (c : Continuous f) (p : Function.Periodic f T) :
    ∃ u v : ℝ → ℝ, Continuous u ∧ Continuous v ∧ Function.Periodic u π ∧
      Function.Antiperiodic v π ∧ f=fun t => u t+v t := by
  refine ⟨fun x => (f x+f (x+π))/2,fun x => (f x-f (x+π))/2,
    by fun_prop,by fun_prop,?_,?_,?_⟩
  · intro x
    dsimp only
    rw [show x+π+π=x+T by unfold T;ring,p]
    ring
  · intro x
    dsimp only
    rw [show x+π+π=x+T by unfold T;ring,p]
    ring
  · funext x; ring

theorem mixed {u v : ℝ → ℝ} (p : Function.Periodic u π)
    (q : Function.Antiperiodic v π) : prod u v=0 :=
  anti_mean (f:=fun t => u t*v t) (fun t => by simp [p t,q t])

theorem split_mass_parity {u v : ℝ → ℝ} (a : Continuous u) (b : Continuous v)
    (p : Function.Periodic u π) (q : Function.Antiperiodic v π) :
    mass (fun t => u t+v t)=mass u+mass v := by
  rw [mass_add a b,mixed p q,mul_zero,add_zero]

namespace Frame
variable (F : Frame) {f g : ℝ → ℝ}
theorem full (c : Continuous f) (p : Function.Periodic f T) : Function.Periodic (F.H f) T := by
  obtain ⟨u,v,a,b,h,k,rfl⟩ := split_parity c p
  rw [F.add a b]
  exact fun x => by simp only [half_period (F.per h) x,anti_period (F.anti k) x]

theorem split_parity_prod (a : Continuous f) (b : Continuous g)
    (p : Function.Periodic f π) (q : Function.Antiperiodic g π) :
    prod (fun t => f t+g t) (F.H (fun t => f t+g t))=prod f (F.H f)+prod g (F.H g) := by
  rw [prod_add a b (k:=F.H fun x => f x+g x) (F.cont (a.add b)),F.add a b,prod_comm f,prod_comm g,
    prod_add (F.cont a) (F.cont b) a,prod_add (F.cont a) (F.cont b) b,
    mixed (F.per p) q,prod_comm (F.H g) f,mixed p (F.anti q),add_zero,zero_add,
    prod_comm (F.H f),prod_comm (F.H g)]

theorem global_quad (c : Continuous f) (p : Function.Periodic f T) :
    -mass f/2 ≤ prod f (F.H f) ∧ prod f (F.H f) ≤ F.μ*mass f := by
  obtain ⟨u,v,a,b,h,k,rfl⟩ := split_parity c p
  rw [F.split_parity_prod a b h k,split_mass_parity a b h k]
  have x := F.per_quad a h
  have y := F.anti_quad b k
  constructor
  · linarith [x.1,y.1]
  · linarith [x.2,(F.anti_estimate b k).2,mul_le_mul_of_nonneg_right F.μ_half (mass_nn u)]

theorem global_perp (c : Continuous f) (p : Function.Periodic f T)
    (X : 1/2 ≤ mass F.X) (z : prod F.X f=0) : prod f (F.H f) ≤ mass f/2 := by
  obtain ⟨u,v,a,b,h,k,rfl⟩ := split_parity c p
  rw [F.split_parity_prod a b h k,split_mass_parity a b h k]
  rw [prod_comm,prod_add a b F.cx,mixed h F.px,zero_add,prod_comm] at z
  linarith [(F.per_quad a h).2,F.anti_perp b k z,
    mul_le_mul_of_nonneg_right (show mass F.Y ≤ 1/2 by linarith [F.total]) (mass_nn v)]
end Frame

end

section

open Real

theorem mass_comb {f g : ℝ → ℝ} (c : Continuous f) (d : Continuous g) (b : ℝ) :
    mass (fun t => b*f t+g t)=b^2*mass f+mass g+2*(b*prod f g) := by
  have e : Continuous (fun t => b*f t) := continuous_const.mul c
  rw [mass_add e d,mass_scale,prod_scale]

theorem per_comb {f g : ℝ → ℝ} {t : ℝ} (p : Function.Periodic f t)
    (q : Function.Periodic g t) (b : ℝ) : Function.Periodic (fun x => b*f x+g x) t :=
  fun x => by simp only [p x,q x]

namespace Frame
variable (F : Frame) {f g : ℝ → ℝ}

theorem quad_comb (c : Continuous f) (d : Continuous g)
    (p : Function.Periodic f T) (q : Function.Periodic g T) (b : ℝ) :
    prod (fun t => b*f t+g t) (F.H (fun t => b*f t+g t)) =
      b^2*prod f (F.H f)+prod g (F.H g)+2*b*prod g (F.H f) := by
  have a : Continuous (fun t => b*f t) := continuous_const.mul c
  have e : Continuous (fun t => b*F.H f t) := continuous_const.mul (F.cont c)
  have z : Continuous (fun t => b*F.H f t+F.H g t) := e.add (F.cont d)
  rw [F.comb c d,prod_add a d z,prod_scale,prod_comm f,prod_comm g,
    prod_add e (F.cont d) c,prod_add e (F.cont d) d,prod_scale,prod_scale,
    prod_comm (F.H f) f,prod_comm (F.H g) f,prod_comm (F.H f) g,
    prod_comm (F.H g) g,F.symmetry c d p q]
  ring

theorem polarization {K : ℝ} (k : 0<K) (c : Continuous f) (p : Function.Periodic f T)
    (up : ∀ g : ℝ → ℝ, Continuous g → Function.Periodic g T → prod g (F.H g) ≤ K*mass g)
    (lo : ∀ g : ℝ → ℝ, Continuous g → Function.Periodic g T → -K*mass g ≤ prod g (F.H g)) :
    mass (F.H f) ≤ K^2*mass f := by
  have d := F.cont c
  have q := F.full c p
  have a := up (fun t => K*f t+F.H f t) ((continuous_const.mul c).add d) (per_comb p q K)
  have b := lo (fun t => -K*f t+F.H f t) ((continuous_const.mul c).add d) (per_comb p q (-K))
  rw [F.quad_comb c d p q,prod_self,mass_comb c d] at a b
  apply le_of_mul_le_mul_left _ k
  linarith

theorem bound (c : Continuous f) (p : Function.Periodic f T) :
    mass (F.H f) ≤ F.μ^2*mass f := by
  apply F.polarization F.μ_pos c p (fun _ h q => (F.global_quad h q).2)
  intro g a b
  linarith [(F.global_quad a b).1,mul_le_mul_of_nonneg_right F.μ_half (mass_nn g)]

theorem per_bound (c : Continuous f) (p : Function.Periodic f π) :
    mass (F.H f) ≤ (1/2)^2*mass f := by
  have d := F.cont c
  have q := F.per p
  have a := (F.per_quad (f:=fun t => 1/2*f t+F.H f t) ((continuous_const.mul c).add d)
    (per_comb p q (1/2))).2
  have b := (F.per_quad (f:=fun t => -(1/2)*f t+F.H f t) ((continuous_const.mul c).add d)
    (per_comb p q (-(1/2)))).1
  rw [F.quad_comb c d (half_period p) (half_period q),prod_self,mass_comb c d] at a b
  linarith
end Frame

end

section

open Real
namespace Oval
variable (E : Oval) {h y f : ℝ → ℝ}

theorem halfA : Function.Periodic E.A π := by
  intro x; simp [A,C,E.halfD x,E.antiX x,E.antiY x]

theorem halfB : Function.Periodic E.B π := by
  intro x; simp [B,S,E.halfD x,E.antiX x,E.antiY x]

theorem anti_compatible (p : Function.Antiperiodic f π) : E.Compatible f :=
  ⟨mixed E.halfA p,mixed E.halfB p⟩

theorem sharp_bound (c : Continuous f) (p : Function.Periodic f T) :
    mass (E.inv f) ≤ (E.R/(E.a+E.b))^2*mass f := by
  rw [E.frame_inv c,R,← E.frame_μ]
  exact E.frame.bound c p

theorem anti_inv (c : Continuous f) (p : Function.Antiperiodic f π) :
    Function.Antiperiodic (E.inv f) π := by
  rw [E.frame_inv c]
  exact E.frame.anti p

theorem per_inv (c : Continuous f) (p : Function.Periodic f π) :
    Function.Periodic (E.inv f) π := by
  rw [E.frame_inv c]
  exact E.frame.per p

theorem sharp_solution (c : Continuous f) (p : Function.Periodic f T)
    (m : E.Compatible f) :
    ∃ h y, E.Solution h y f ∧
      mass h ≤ (E.R/(E.a+E.b))^2*mass f ∧
      ∀ K, (∀ x, |f x| ≤ K) → ∀ x, h x^2 ≤ E.gain*K^2 := by
  obtain ⟨y,s⟩ := E.inverse c p m
  exact ⟨_,y,s,E.sharp_bound c p,fun _ u => E.uniform c u⟩

theorem cLin (u v : ℝ) : Continuous (E.Lin u v) :=
  (continuous_const.mul E.contA).add (continuous_const.mul E.contB)

theorem pLin (u v : ℝ) : Function.Periodic (E.Lin u v) π :=
  fun x => by simp only [Lin,E.halfA x,E.halfB x]

theorem proj_per (h y : ℝ → ℝ) : Function.Periodic (E.proj h y) π := by
  obtain ⟨u,v,m⟩ := E.proj_lin h y
  rw [m];exact E.pLin u v
theorem proj_cont (h y : ℝ → ℝ) : Continuous (E.proj h y) := by
  obtain ⟨u,v,m⟩ := E.proj_lin h y
  rw [m];exact E.cLin u v

variable {E}
theorem Compatible.proj (m : E.Compatible f) (c : Continuous f) (h y : ℝ → ℝ) :
    prod (E.proj h y) f=0 := by
  obtain ⟨u,v,k⟩ := E.proj_lin h y
  change prod E.A f=0 ∧ prod E.B f=0 at m
  rw [k]
  unfold Lin
  rw [prod_add (f:=fun t => u*E.A t) (g:=fun t => v*E.B t)
    (continuous_const.mul E.contA) (continuous_const.mul E.contB) c,
    prod_scale,prod_scale,m.1,m.2]
  ring

namespace Solution
variable (s : E.Solution h y f)
include s

theorem proj_eq : E.inv f=fun t => h t-E.proj h y t :=
  funext fun x => (s.representation x).symm

theorem minimum (m : E.Compatible h) : mass h ≤ mass (E.inv f) := by
  rw [s.proj_eq,mass_sub s.ch (E.proj_cont h y),prod_comm,m.proj s.ch h y]
  linarith [mass_nn (E.proj h y)]

theorem anti_minimum (p : Function.Antiperiodic f π) : mass (E.inv f) ≤ mass h := by
  have e : h=fun t => E.inv f t+E.proj h y t := funext s.representation'
  have j := mass_add (E.cont_inv s.cf) (E.proj_cont h y)
  rw [←e,prod_comm,mixed (E.proj_per h y) (E.anti_inv s.cf p)] at j
  linarith [mass_nn (E.proj h y)]

theorem gap (m : E.Compatible h) :
    mass h ≤ (E.R/(E.a+E.b))^2*mass f :=
  (s.minimum m).trans (E.sharp_bound s.cf s.pf)

theorem stronger_gap (m : E.Compatible h) (p : Function.Periodic f π) :
    mass h ≤ (1/2)^2*mass f := by
  apply (s.minimum m).trans
  rw [E.frame_inv s.cf]
  exact E.frame.per_bound s.cf p

end Solution
end Oval

end

end MigrationGeometry.Focus

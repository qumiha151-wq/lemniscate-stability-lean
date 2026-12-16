import LemniscateSpectrum.Evolution
import LemniscateSpectrum.Invariants
import LemniscateSpectrum.Comparison
import LemniscateSpectrum.Boundary

/-! Cyclic decomposition by finitely many translates and extension to the line. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

namespace LinearODE
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : ℝ → E →L[ℝ] E}

theorem backward {f : ℝ → E} (h : ∀ x, HasDerivAt f (A x (f x)) x) (x : ℝ) :
    HasDerivAt (fun t => f (-t)) ((-A (-x)) (f (-x))) x := by
  apply ((h (-x)).scomp x (hasDerivAt_id' x).neg).congr_deriv
  simp

theorem global (ha : Continuous A) {f g : ℝ → E}
    (hf : ∀ x, HasDerivAt f (A x (f x)) x)
    (hg : ∀ x, HasDerivAt g (A x (g x)) x) (e : f 0 = g 0) (x : ℝ) : f x = g x := by
  rcases le_total 0 x with p|p
  · exact unique (P:=x) ha (fun t _ => hf t) (fun t _ => hg t) e (right_mem_Icc.mpr p)
  · have h : Continuous (fun t => -A (-t)) := (ha.comp continuous_id.neg).neg
    have m := unique (P:=-x) (A:=fun t => -A (-t)) h
      (f:=fun t => f (-t)) (g:=fun t => g (-t))
      (fun t _ => backward hf t) (fun t _ => backward hg t)
      (by simp only [neg_zero,e]) (right_mem_Icc.mpr (neg_nonneg.mpr p))
    simpa only [neg_neg] using m

end LinearODE

namespace Cell
variable {P : ℝ} (C : Cell P)

theorem periodic : Function.Periodic C.U P ∧ Function.Periodic C.W P := by
  let a := fun x => -3*(C.U (x+P) + C.U x)
  let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun x =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (a x • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have cu := continuous_iff_continuousAt.mpr fun x => (C.U_rate x).continuousAt
  have k : Continuous A := by
    rw [continuous_clm_apply]
    intro v
    change Continuous (fun x => (v.2, a x * v.1))
    unfold a
    fun_prop
  let d := fun x => (C.U (x+P)-C.U x,C.W (x+P)-C.W x)
  have r (x : ℝ) : HasDerivAt d (A x (d x)) x := by
    have f := ((C.U_rate (x+P)).comp x ((hasDerivAt_id' x).add_const P)).sub (C.U_rate x)
    have g := ((C.W_rate (x+P)).comp x ((hasDerivAt_id' x).add_const P)).sub (C.W_rate x)
    apply (f.prodMk g).congr_deriv
    change (_,_) = (C.W (x+P)-C.W x,a x*(C.U (x+P)-C.U x))
    unfold a; apply Prod.ext <;> dsimp <;> ring
  have z (x : ℝ) : HasDerivAt (fun _ => (0:ℝ × ℝ)) (A x 0) x := by
    rw [map_zero]; exact hasDerivAt_const _ _
  have e : d 0 = 0 := by simp [d,C.startU,C.endU,C.left,C.right]
  have b := LinearODE.global k r z e
  exact ⟨fun t => sub_eq_zero.mp (congrArg Prod.fst (b t)),
    fun t => sub_eq_zero.mp (congrArg Prod.snd (b t))⟩

theorem uperiod : Function.Periodic C.U P := C.periodic.1
theorem wperiod : Function.Periodic C.W P := C.periodic.2

end Cell

end

section

namespace Jet
variable {P : ℝ} {X : Jet} {ζ : ℂ}

/-- Quasiperiodicity of the scalar alone. -/
def Twist (P : ℝ) (ζ : ℂ) (f : ℝ → ℂ) := ∀ t, f (t+P) = ζ * f t

theorem Twist.next {f g : ℝ → ℂ} (a : Twist P ζ f) (d : ∀ x, HasDerivAt f (g x) x) :
    Twist P ζ g := by
  intro t
  have k := (d (t+P)).comp_add_const t P
  rw [show (fun x => f (x+P)) = (fun x => ζ*f x) from funext a] at k
  exact k.unique ((d t).const_mul _)

theorem Twist.seam (a : Twist P ζ X.f) (s : X.Smooth) (u : ‖ζ‖ = 1) :
    X.Matches P ζ ∧ X.jump P ζ = 0 := by
  have b := a.next s.df
  have c := b.next s.dy
  have d := c.next s.dh
  have atP {f : ℝ → ℂ} (v : Twist P ζ f) : f P = ζ*f 0 := by
    simpa only [zero_add] using v 0
  exact ⟨⟨atP a,atP b,atP d⟩,by rw [jump,atP c,←mul_assoc,(unit_prod u).1,one_mul,sub_self]⟩

theorem Twist.many {f : ℝ → ℂ} (a : Twist P ζ f) (n : ℕ) (t : ℝ) :
    f (t+n*P) = ζ^n * f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,a _,ih,pow_succ']
    ring

def shift (X : Jet) (p : ℝ) : Jet :=
  ⟨fun t => X.f (t+p),fun t => X.y (t+p),fun t => X.h (t+p),fun t => X.j (t+p),
    fun t => X.l (t+p)⟩

theorem Smooth.shift (s : X.Smooth) (p : ℝ) : (X.shift p).Smooth :=
  ⟨fun x => (s.df _).comp_add_const x p,fun x => (s.dy _).comp_add_const x p,
    fun x => (s.dh _).comp_add_const x p,fun x => (s.dj _).comp_add_const x p,
    s.cl.comp (continuous_id.add continuous_const)⟩
end Jet

namespace Cell
variable {P : ℝ} (C : Cell P)

structure Full (w : ℂ) (X : Jet) : Prop where
  smooth : X.Smooth
  eqn : ∀ t : ℝ, C.op X t = w*X.f t

def PeriodicMode (n : ℕ) (w : ℂ) := ∃ X, C.Full w X ∧
    Function.Periodic X.f (n*P) ∧ ∃ t, X.f t ≠ 0

theorem op_shift (X : Jet) (t : ℝ) (n : ℕ) :
    C.op (X.shift (n*P)) t = C.op X (t+n*P) := by
  simp only [op,Jet.shift,C.uperiod.nat_mul n t,C.wperiod.nat_mul n t]

theorem extend (w : ℂ) (v : Data) : C.Full w (C.ivp w 0 v) :=
  ⟨C.ivp_smooth _ _ continuous_zero,fun t => by rw [ivp_op,Pi.zero_apply,add_zero]⟩

variable {C} {w : ℂ} {X Y : Jet}

theorem Full.restrict (a : C.Full w X) : C.Equation X w := fun t _ => a.eqn t

theorem Full.evolves (a : C.Full w X) (x : ℝ) :
    HasDerivAt X.data (C.system w x (X.data x)) x := by
  have k := a.eqn x
  have eq : X.l x = C.tail w x (X.data x) := by
    unfold op at k
    simp only [tail, Jet.data]
    linear_combination -(1/4:ℂ)*k
  have s := a.smooth
  exact (s.df x).prodMk ((s.dy x).prodMk ((s.dh x).prodMk ((s.dj x).congr_deriv eq)))

theorem Full.unique (a : C.Full w X) (b : C.Full w Y) (k : X.data 0 = Y.data 0) :
    ∀ t, X.data t = Y.data t :=
  LinearODE.global (C.sys_time w) a.evolves b.evolves k

theorem Full.lin (a : C.Full w X) (b : C.Full w Y) (r s : ℂ) : C.Full w (X.lin Y r s) := by
  refine ⟨a.smooth.lin b.smooth _ _,fun t => ?_⟩
  rw [op_lin,a.eqn,b.eqn]
  simp only [Jet.lin];ring

end Cell

end

section

namespace Cell
variable {P : ℝ} {C : Cell P} {w ζ : ℂ} {X : Jet}

theorem Full.zero (a : C.Full w X) (e : X.data 0 = 0) (t : ℝ) : X.data t = 0 := by
  have b := a.lin a 0 0
  have u := a.unique b (by simp only [Jet.data_lin,zero_smul,add_zero,e]) t
  simpa only [Jet.data_lin,zero_smul,add_zero] using u

theorem Full.local_nonzero (a : C.Full w X) (v : ∃ t, X.f t ≠ 0) : X.Nonzero P := by
  by_contra h
  obtain ⟨t,k⟩ := v
  obtain ⟨b,c,d,e,_⟩ := a.smooth.zero C.pos h 0 (left_mem_Icc.mpr C.pos.le)
  have z : X.data 0 = 0 := by simp only [Jet.data,b,c,d,e];rfl
  exact k (congrArg Prod.fst (a.zero z t))

theorem Full.shift (a : C.Full w X) : C.Full w (X.shift P) := by
  refine ⟨a.smooth.shift P, fun t => ?_⟩
  have e := (C.op_shift X t 1).trans (a.eqn _)
  rw [Nat.cast_one,one_mul] at e
  exact e

theorem Full.twist (a : C.Full w X) (e : X.data P = ζ • X.data 0) :
    Jet.Twist P ζ X.f := by
  have k := a.lin a ζ 0
  have p : (X.shift P).data 0 = (X.lin X ζ 0).data 0 := by
    rw [Jet.data_lin,zero_smul,add_zero]
    simpa only [Jet.data,Jet.shift,zero_add] using e
  intro t
  have h := congrArg Prod.fst (a.shift.unique k p t)
  simpa only [Jet.data,Jet.lin,Jet.shift,zero_mul,add_zero] using h

theorem Full.local_mode (a : C.Full w X) (q : Jet.Twist P ζ X.f) (u : ‖ζ‖ = 1)
    (v : ∃ t, X.f t ≠ 0) : C.Mode ζ w := by
  obtain ⟨m,j⟩ := q.seam a.smooth u
  exact ⟨X,⟨a.smooth,m,a.restrict⟩,j,a.local_nonzero v⟩

theorem State.matched (s : C.State ζ w X) (u : ‖ζ‖ = 1) (k : X.jump P ζ = 0) :
    X.data P = ζ • X.data 0 := by
  have h := sub_eq_zero.mp k
  have e : X.h P = ζ * X.h 0 := by
    rw [←h,←mul_assoc,(Jet.unit_prod u).2,one_mul]
  simp only [Jet.data,s.seam.m0,s.seam.m1,e,s.seam.m3]
  rfl

theorem Mode.extend (r : C.Mode ζ w) (u : ‖ζ‖ = 1) :
    ∃ Y, C.Full w Y ∧ Jet.Twist P ζ Y.f ∧ ∃ t, Y.f t ≠ 0 := by
  obtain ⟨X,s,j,t,p,k⟩ := r
  let Y := C.ivp w 0 (X.data 0)
  have b : C.Full w Y := C.extend _ _
  have z : Y.data 0 = X.data 0 := C.ivp_zero _ _ continuous_zero
  have h := b.restrict.unique s.eqn b.smooth s.smooth z
  refine ⟨Y,b,b.twist ?_,t,fun e => k ?_⟩
  · rw [h (right_mem_Icc.mpr C.pos.le),z,s.matched u j]
  · exact (congrArg Prod.fst (h p)).symm.trans e

theorem Mode.repeat {z : Circle} {n : ℕ} (r : C.Mode z w) (q : z^n = 1) :
    C.PeriodicMode n w := by
  obtain ⟨Y,b,p,h⟩ := r.extend z.norm_coe
  refine ⟨Y,b,fun t => ?_,h⟩
  rw [p.many,←Circle.coe_pow,q,Circle.coe_one,one_mul]

end Cell

end

section

open Finset

/-- Finite cyclic sum. There is no convergence hypothesis on a Fourier series. -/
def cyclic (P : ℝ) (n : ℕ) (a : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ range n, a^k * f (t+k*P)

namespace Jet
variable {P : ℝ} {a : ℂ} {f g : ℝ → ℂ} {n : ℕ}

theorem cycle_shift (p : Function.Periodic f (n*P)) (q : a^n = 1) (t : ℝ) :
    a * cyclic P n a f (t+P) = cyclic P n a f t := by
  let h := fun k : ℕ => a^k * f (t+k*P)
  have e : h n = h 0 := by simp [h,q,p t]
  have s : ∑ k ∈ range n, h (k+1) = ∑ k ∈ range n, h k := by
    apply add_right_cancel (b:=h 0)
    calc
      _ = ∑ k ∈ range (n+1), h k := (sum_range_succ' h n).symm
      _ = _ := by rw [sum_range_succ,e]
  unfold cyclic
  rw [mul_sum,← show ∑ k ∈ range n, h (k+1) = ∑ k ∈ range n, a^k*f (t+k*P) from s]
  refine sum_congr rfl (fun k _ => ?_)
  dsimp [h]
  rw [pow_succ',Nat.cast_succ,add_mul,one_mul,show t+P+k*P=t+(k*P+P) by ring,mul_assoc]

theorem cycle_twist (p : Function.Periodic f (n*P)) (q : a^n = 1) (h : a ≠ 0) :
    Twist P a⁻¹ (cyclic P n a f) := by
  intro t
  rw [← cycle_shift p q t,inv_mul_cancel_left₀ h]

theorem cycle_diff (d : ∀ x, HasDerivAt f (g x) x) (t : ℝ) :
    HasDerivAt (cyclic P n a f) (cyclic P n a g t) t :=
  HasDerivAt.fun_sum (A:=fun k : ℕ => fun x => a^k*f (x+k*P))
    (A':=fun k : ℕ => a^k*g (t+k*P))
    (fun k _ => ((d _).comp_add_const t (k*P)).const_mul (a^k))

def project (X : Jet) (P : ℝ) (n : ℕ) (a : ℂ) : Jet :=
  ⟨cyclic P n a X.f,cyclic P n a X.y,cyclic P n a X.h,cyclic P n a X.j,cyclic P n a X.l⟩

theorem Smooth.project {X : Jet} (s : X.Smooth) (P : ℝ) (n : ℕ) (a : ℂ) :
    (X.project P n a).Smooth := by
  refine ⟨cycle_diff s.df,cycle_diff s.dy,cycle_diff s.dh,cycle_diff s.dj,?_⟩
  simp only [Jet.project]
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (s.cl.comp (continuous_id.add continuous_const))

end Jet

end

section

open Real Finset
namespace Cyclic
variable {n k : ℕ}

def generator (n : ℕ) : Circle := Circle.exp (2*π/n)

theorem order (p : 0 < n) : generator n ^ n = 1 := by
  unfold generator
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [←Circle.exp_natCast_mul,mul_div_cancel₀ _ h,Circle.exp_two_pi]

theorem primitive (h : 0 < k) (u : k < n) : generator n ^ k ≠ 1 := by
  have a : (0:ℝ) < k := by exact_mod_cast h
  have b : (k:ℝ) < n := by exact_mod_cast u
  have t : (k:ℝ)*(2*π/n) < 2*π := by
    rw [← mul_div_assoc,div_lt_iff₀ (a.trans b)]
    nlinarith [Real.pi_pos]
  have d : 0 < (k:ℝ)*(2*π/n) := by have := a.trans b; positivity
  intro m
  rw [generator,←Circle.exp_natCast_mul,←Circle.exp_two_pi] at m
  exact t.ne (Circle.exp_injOn_Ioc (show 2*π-0 ≤ 2*π by linarith)
    ⟨d,t.le⟩ ⟨by positivity,le_rfl⟩ m)

theorem orbit (p : 0 < n) (k : ℕ) : ((generator n ^ k)⁻¹)^n = 1 := by
  rw [inv_pow,←pow_mul,Nat.mul_comm,pow_mul,order p,one_pow,inv_one]

theorem sum_power (p : 0 < n) (u : k < n) :
    ∑ j ∈ range n, ((generator n ^ j:Circle):ℂ)^k = if k = 0 then (n:ℂ) else 0 := by
  by_cases h : k = 0
  · simp [h]
  rw [if_neg h]
  have f : ((generator n : Circle):ℂ)^k ≠ 1 := by
    rw [←Circle.coe_pow]
    exact fun e => primitive (Nat.pos_of_ne_zero h) u (Circle.ext e)
  have g : (((generator n:Circle):ℂ)^k)^n = 1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,←Circle.coe_pow,order p,Circle.coe_one,one_pow]
  have d := geom_sum_mul (((generator n:Circle):ℂ)^k) n
  rw [g,sub_self] at d
  refine Eq.trans ?_ ((mul_eq_zero.mp d).resolve_right (sub_ne_zero.mpr f))
  refine sum_congr rfl (fun j _ => ?_)
  rw [Circle.coe_pow,←pow_mul,Nat.mul_comm,pow_mul]

end Cyclic

end

section

open Finset
namespace Cell
variable {P : ℝ} (C : Cell P) (n : ℕ) (a : ℂ)

theorem op_project (X : Jet) (t : ℝ) :
    C.op (X.project P n a) t = cyclic P n a (C.op X) t := by
  simp only [op,Jet.project,cyclic,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  rw [C.uperiod.nat_mul k t,C.wperiod.nat_mul k t]
  ring

variable {C} {w : ℂ} {X : Jet}

theorem Full.project (s : C.Full w X) : C.Full w (X.project P n a) := by
  refine ⟨s.smooth.project P n a,fun t => ?_⟩
  rw [op_project]
  simp only [cyclic,Jet.project,s.eqn,mul_sum]
  exact sum_congr rfl (fun k _ => by ring)

variable {n}

theorem Full.component (s : C.Full w X) (p : Function.Periodic X.f (n*P))
    {z : Circle} (h : z^n = 1) (v : ∃ t, cyclic P n z X.f t ≠ 0) :
    C.Mode (z⁻¹:Circle) w := by
  have r : (z:ℂ)^n = 1 := by rw [←Circle.coe_pow,h,Circle.coe_one]
  have e : Jet.Twist P (z⁻¹:Circle) (X.project P n z).f := by
    rw [Circle.coe_inv]
    exact Jet.cycle_twist p r z.coe_ne_zero
  exact (s.project n z).local_mode e (Circle.norm_coe _) v

end Cell

theorem average_one {P : ℝ} {f : ℝ → ℂ} (p : Function.Periodic f P) (n : ℕ) (t : ℝ) :
    cyclic P n 1 f t = n * f t := by
  unfold cyclic
  have h (k : ℕ) : (1:ℂ)^k * f (t+k*P) = f t := by rw [p.nat_mul k t,one_pow,one_mul]
  simp only [h,sum_const,card_range,nsmul_eq_mul]

end

section

open Finset

theorem reconstruct (P : ℝ) {n : ℕ} (h : 0 < n) (f : ℝ → ℂ) (t : ℝ) :
    ∑ j ∈ range n, cyclic P n (Cyclic.generator n ^ j:Circle) f t = n * f t := by
  unfold cyclic
  rw [sum_comm]
  calc
    _ = ∑ k ∈ range n, (if k = 0 then (n:ℂ) else 0) * f (t+k*P) := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [←sum_mul,Cyclic.sum_power h (mem_range.mp hk)]
    _ = _ := by simp [ite_mul,h]

namespace Cell
variable {P : ℝ} {C : Cell P} {w : ℂ} {X : Jet} {n : ℕ}

theorem component_ne (hn : 0 < n) {f : ℝ → ℂ} {t : ℝ} (h : f t ≠ 0) :
    ∃ z : Circle, z^n = 1 ∧ cyclic P n z f t ≠ 0 := by
  have e : ∃ j ∈ Finset.range n, cyclic P n (Cyclic.generator n ^ j:Circle) f t ≠ 0 := by
    by_contra! r
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') h
      ((reconstruct P hn f t).symm.trans (sum_eq_zero r))
  obtain ⟨j,_,b⟩ := e
  exact ⟨Cyclic.generator n ^ j,by rw [←pow_mul,Nat.mul_comm,pow_mul,Cyclic.order hn,one_pow],b⟩

theorem floquet (C : Cell P) (w : ℂ) (hn : 0 < n) :
    C.PeriodicMode n w ↔ ∃ z : Circle, z^n = 1 ∧ C.Mode z w := by
  refine ⟨?_,fun ⟨_,q,r⟩ => r.repeat q⟩
  rintro ⟨X,s,p,t,h⟩
  obtain ⟨z,q,b⟩ := component_ne (P:=P) hn h
  exact ⟨z⁻¹,by rw [inv_pow,q,inv_one],s.component p q ⟨t,b⟩⟩

/-- If all non-periodic components vanish, the mode is already periodic
on the coefficient cell. This also applies at the neutral eigenvalue. -/
theorem Full.descend (s : C.Full w X) (hn : 0 < n) (p : Function.Periodic X.f (n*P))
    (h : ∀ z : Circle, z^n = 1 → C.Mode z w → z = 1) :
    Function.Periodic X.f P := by
  intro t
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℂ) |>.mpr hn.ne')
  rw [← reconstruct P hn X.f,← reconstruct P hn X.f]
  refine sum_congr rfl (fun j _ => ?_)
  let z := Cyclic.generator n ^ j
  have b : z^n = 1 := by
    unfold z
    rw [←pow_mul,Nat.mul_comm,pow_mul,Cyclic.order hn,one_pow]
  by_cases q : ∃ r, cyclic P n z X.f r ≠ 0
  · have a := h _ (Cyclic.orbit hn j) (s.component p b q)
    have u : z = 1 := inv_eq_one.mp a
    have e := Jet.cycle_shift p (show (z:ℂ)^n = 1 by rw [←Circle.coe_pow,b,Circle.coe_one]) t
    rw [show (z:ℂ) = 1 from congrArg (fun x : Circle => (x:ℂ)) u,one_mul] at e
    change cyclic P n z X.f (t+P) = cyclic P n z X.f t
    rw [u,Circle.coe_one]
    exact e
  · push Not at q
    exact (q _).trans (q _).symm

end Cell

end

end LemniscateSpectrum

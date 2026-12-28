import LengthGrowth.LongChords.ZeroOverlap

/-! # The differentiated velocity term and the regularization of the pressure -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {w₁ w₂ : Axis K ε m}

def spatial (k d m : ℝ) (f g : ℝ → ℝ) (h x : ℝ) :=
  linear k d (rate m h f x) (rate m h g x) (rate m h (deriv f) x) (rate m h (deriv g) x)

theorem spatial_ct (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (m h) :
    Continuous (spatial k d m f g h) :=
  linear_ct l e (crate p.ct m h) (crate q.ct m h) (crate p.cd m h) (crate q.cd m h)

theorem sec_d (p : Loop f) (x h) :
    HasDerivAt (secant h f) (secant h (deriv f) x) x := by
  have a := ((p.dx (x+h)).comp x ((hasDerivAt_id' x).add_const h)).sub (p.dx x)
  simpa only [mul_one] using! a.div_const h

theorem per_sec (p : Periodic f) (h) : Periodic (secant h f) := by
  intro x
  rw [secant,secant,show x+1+h=x+h+1 by ring,p _,p _]

theorem integrated_flux (l : 0<k) (e : 0<d) (p : Loop f) (q : Loop g) (v : Loop V) (m h) :
    pair (force k d m f g h) (secant h (deriv V))=
      -pair (spatial k d m f g h) (secant h V) :=
  Equation.loop_parts (cforce l e p.ct q.ct m h) (secant_cont v.ct h)
    (spatial_ct l e p q m h) (secant_cont v.cd h) (force_space l e p q m h)
    (fun x => sec_d v x h)
    (by rw [bd (per_force p.per q.per k d m h),bd (per_sec v.per h)])

theorem rate_est (u : Axis K ε m) (i : 0<h) (x) :
    |rate m h (deriv u.X) x|≤(K/h)*(u.g (x+h)+u.g x) := by
  have a (x) : |deriv u.X x|≤u.g x := by
    rw [(u.dx x).deriv,abs_mul,abs_of_pos (u.pg' x)]
    exact mul_le_of_le_one_right (u.pg' x).le (u.boundT x)
  rw [rate,abs_div,abs_of_pos (mul_pos u.mass i),
    show ∀ r : ℝ,r/(m*h)=(1/m)/h*r by intro;ring]
  exact mul_le_mul (div_le_div_of_nonneg_right u.lower i.le)
    ((abs_sub _ _).trans (add_le_add (a _) (a _))) (abs_nonneg _) (by have := u.nonneg;positivity)
end Cap

end

/-! ## Cost of a differentiated velocity term -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {w₁ w₂ : Axis K ε m}

def fluxConstant (k d K a : ℝ) := (3/k)/d^2*2*K/a^2

theorem piece_est (l : 0<k) (e : 0<d) (u v : Axis K ε m) (z : v.g=u.g)
    (i : 0<a) (r : a≤h) (x) :
    |spatial k d m u.X v.X h x*secant h u.U₁ x|≤
      fluxConstant k d K a*bridge u.g (fun x => |u.U₁ x|) h x := by
  have t := i.trans_le r
  have b := u.nonneg
  have j := rate_est v t x
  rw [z] at j
  have w := (linear_cap l e (rate m h u.X x) (rate m h v.X x) _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (rate_est u t x) j) (by positivity))
  have y : |secant h u.U₁ x|≤(|u.U₁ (x+h)|+|u.U₁ x|)/h := by
    rw [secant,abs_div,abs_of_pos t]
    exact div_le_div_of_nonneg_right (abs_sub _ _) t.le
  rw [abs_mul]
  have j₁ := u.pg' x
  have j₂ := u.pg' (x+h)
  refine (mul_le_mul w y (abs_nonneg _) (by positivity)).trans ?_
  unfold fluxConstant bridge
  rw [show (3/k)/d^2*(K/h*(u.g (x+h)+u.g x)+K/h*(u.g (x+h)+u.g x))*
      ((|u.U₁ (x+h)|+|u.U₁ x|)/h)=
      (3/k)/d^2*2*K/h^2*((u.g (x+h)+u.g x)*(|u.U₁ (x+h)|+|u.U₁ x|)) by ring]
  gcongr

theorem error_est (l : 0<k) (e : 0<d) (u v : Axis K ε m) (z : v.g=u.g)
    (i : 0<a) (r : a≤h) :
    |pair (force k d m u.X v.X h) (secant h (deriv u.U₁))|≤fluxConstant k d K a*overlap u h := by
  rw [integrated_flux l e (loopX u) (loopX v) (loopU u),abs_neg,overlap,←total_scale]
  let c := spatial_ct l e (loopX u) (loopX v) m h
  have p := loopU u
  have b : Continuous (bridge u.g (fun x => |u.U₁ x|) h) :=
    continuousOn_univ.mp (slice_ct (bridge_ct u.cg p.ct.abs).continuousOn (mem_univ h))
  exact (total_abs _).trans (total_mon (c.mul (secant_cont p.ct h)).abs
    (continuous_const.mul b) (piece_est l e u v z i r))
end Cap

end

/-! ## Regularization in the mass equation -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {w₁ w₂ : Axis K ε m}

theorem Band.upper_total (r₀ : Band a b) (y : b≤1)
    (p : ContinuousOn f (Ioi 0)) (q : Continuous g) (v : ∀ h,0≤g h)
    (z : ∀ h∈Icc a b,f h≤g h) :
    logInt a b f≤total g/a := by
  have r : IntervalIntegrable (fun x => g x/a) volume a b :=
    (q.div_const _).intervalIntegrable ..
  have u := intervalIntegral.integral_mono_on r₀.ord (r₀.int p) r
    (fun x i => (div_le_div_of_nonneg_right (z x i) (le_of_lt (r₀.inc i))).trans
      (div_le_div_of_nonneg_left (v x) r₀.pos i.1))
  rw [intervalIntegral.integral_div] at u
  exact u.trans (div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_interval r₀.pos.le r₀.ord y
      (Eventually.of_forall v) (q.intervalIntegrable ..)) r₀.pos.le)

theorem reserve_nn (u : Axis K ε m) (x) : 0≤reserve u x := by
  have := u.pg' x
  unfold reserve
  positivity

theorem burn_est (u : Axis K ε m) (x) :
    |u.g x*u.f x^2-u.drift x|≤ε*K*reserve u x := by
  have i := u.scale
  have a := u.nonneg
  have b := u.pg' x
  have w : |u.f x|≤1+u.f x^2 := by
    linarith only [sq_nonneg (|u.f x|-1),sq_abs (u.f x),sq_nonneg (u.f x)]
  rw [show u.g x*u.f x^2-u.drift x=ε*u.u x*(u.g x*u.f x) by
    unfold Axis.drift forcing;ring,reserve,abs_mul,abs_mul,abs_mul,abs_of_pos b,abs_of_pos i]
  gcongr
  exact u.boundU _

theorem loss_error (l : 0<k) (e : 0<d) (i : 0<h) (u v : Axis K ε m) (r : 0≤β) :
    pair (weight k d m u.X v.X h) (fun x => β*(u.g x*u.f x^2))-
    pair (weight k d m u.X v.X h) (fun x => β*u.drift x) ≤
      ε*β*((4/k*K)*total (reserve u)) := by
  let f := weight k d m u.X v.X h
  have s : Continuous f := (cboth l e (loopX u).ct (loopX v).ct u.mass i).2
  have o : Continuous (fun x => f x*(β*(u.g x*u.f x^2))) := s.mul (continuous_const.mul u.continuous_cost)
  have p : Continuous (fun x => f x*(β*u.drift x)) := s.mul (continuous_const.mul u.continuous_drift)
  rw [show ε*β*(4/k*K*total (reserve u))=ε*β*(4/k*K)*total (reserve u) by ring,
    ←total_scale]
  change pair f _ - pair f _ ≤ _
  rw [show pair f (fun x => β*(u.g x*u.f x^2))=total (fun x => f x*(β*(u.g x*u.f x^2))) from rfl,
    show pair f (fun x => β*u.drift x)=total (fun x => f x*(β*u.drift x)) from rfl,←total_diff o p]
  refine total_mon (o.sub p) (continuous_const.mul (reserve_ct u)) ?_
  intro x
  obtain ⟨j,t⟩ := weight_range l e i (loopX u).ct (loopX v).ct m x
  have w := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (burn_est u x)) (mul_nonneg j r)
  have y := u.nonneg
  have a := u.scale
  have b := reserve_nn u x
  have g := mul_le_mul_of_nonneg_right t (show 0≤β*(ε*K*reserve u x) by positivity)
  change f x*_-f x*_≤_
  unfold f
  linarith only [w,g]
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.integrated_flux
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.error_est
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.loss_error

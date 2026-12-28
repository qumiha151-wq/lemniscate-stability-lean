import LengthGrowth.LongChords.ZeroVisits

/-! # A local oscillator primitive without global winding -/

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
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}

theorem phase_same (l : orbit x=orbit y) (h : momentum x=momentum y) :
    ∃ n : ℤ,x=y+n*Rotor.period := by
  have a : Normalized (fun t => orbit (y+t)) (fun t => momentum (y+t)) (fun _ => 1) := by
    refine ⟨continuous_const,fun t => level _,fun t => ?_,fun t => ?_⟩
    · exact (deriv_orbit (y+t)).comp t ((hasDerivAt_id' t).const_add y)
    · exact (deriv_momentum (y+t)).comp t ((hasDerivAt_id' t).const_add y)
  obtain ⟨n,t⟩ := a.turns (T:=x-y) (by simpa using l) (by simpa using h)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at t
  exact ⟨n,by linarith⟩

def oval (p : Modes.Centered H) (x y : ℝ) : ℝ := by
  classical
  exact if a : ∃ t,x=orbit t ∧ y=momentum t then p.Q a.choose else 0

theorem oval_value (p : Modes.Centered H) (t) :
    oval p (orbit t) (momentum t)=p.Q t := by
  have a : ∃ z,orbit t=orbit z ∧ momentum t=momentum z := ⟨t,rfl,rfl⟩
  rw [oval,dif_pos a]
  obtain ⟨n,l⟩ := phase_same a.choose_spec.1 a.choose_spec.2
  have v : p.Q t=p.Q (a.choose+n • Rotor.period) :=
    congrArg p.Q (by rw [zsmul_eq_mul];exact l)
  rw [v]
  exact (p.loop.zsmul n a.choose).symm

theorem oval_bound (p : Modes.Centered H) (b : 0≤B) (c : ∀ t,|p.Q t|≤B) (x y) :
    |oval p x y|≤B := by
  unfold oval
  split
  · exact c _
  · rwa [abs_zero]

end

/-! ## Local lifting of the oscillator without a global phase -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}

theorem local_lift {f g ν : ℝ → ℝ} (c : 0<r)
    (j : ContinuousOn ν (Icc (x-r) (x+r)))
    (z : ∀ y∈Icc (x-r) (x+r),(f y^2/2)^2+g y^2=1)
    (a : ∀ y∈Icc (x-r) (x+r),HasDerivAt f (g y*ν y) y)
    (b : ∀ y∈Icc (x-r) (x+r),HasDerivAt g (-(f y)^3/2*ν y) y) :
    ∃ φ : ℝ → ℝ, HasDerivAt φ (ν x) x ∧
      ∀ᶠ y in 𝓝 x, f y=orbit (φ y) ∧ g y=momentum (φ y) := by
  let γ (t) := x+r*sin t
  have p (t) : γ t∈Icc (x-r) (x+r) := by
    unfold γ
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left (neg_one_le_sin t) c.le],
      by linarith only [mul_le_mul_of_nonneg_left (sin_le_one t) c.le]⟩
  have d (t) : HasDerivAt γ (r*cos t) t := ((hasDerivAt_sin t).const_mul r).const_add x
  have u : Continuous γ := continuous_iff_continuousAt.mpr fun _ => (d _).continuousAt
  let ω₁ (t) := ν (γ t)*(r*cos t)
  have w : Normalized (f ∘ γ) (g ∘ γ) ω₁ := by
    refine ⟨(j.comp_continuous u p).mul (continuous_const.mul continuous_cos),
      fun t => z _ (p t),fun t => ?_,fun t => ?_⟩
    · convert! (a _ (p t)).comp t (d t) using 1
      exact (mul_assoc _ _ _).symm
    · convert! (b _ (p t)).comp t (d t) using 1
      exact (mul_assoc _ _ _).symm
  obtain ⟨φ,e,l,m,_⟩ := w.phase (T:=0) rfl rfl
  let β (y) := arcsin ((y-x)/r)
  have t : β x=0 := by simp [β]
  have v : ∀ᶠ y in 𝓝 x,γ (β y)=y := by
    filter_upwards [Metric.ball_mem_nhds x c] with y h
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h
    unfold γ β
    rw [Real.sin_arcsin ((le_div_iff₀ c).mpr (by linarith only [h.1]))
      ((div_le_iff₀ c).mpr (by linarith only [h.2])),mul_div_cancel₀ _ c.ne',add_sub_cancel]
  have r₀ : HasDerivAt γ r (β x) := by simpa only [t,cos_zero,mul_one] using d 0
  have h := r₀.of_local_left_inverse (show ContinuousAt β x by unfold β;fun_prop) c.ne' v
  refine ⟨φ ∘ β,?_,?_⟩
  · convert! (e (β x)).comp x h using 1
    simp only [ω₁,t,γ,sin_zero,mul_zero,add_zero,cos_zero,mul_one]
    field_simp
  · filter_upwards [v] with y i
    simpa only [Function.comp_apply,i] using And.intro (l (β y)) (m (β y))

end

/-! ## The local normalized oscillator in the bending label -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}

namespace Axis
variable (w : Axis K ε m)

def root (x : ℝ) := √(√(w.square x))
def mark (x : ℝ) := w.u x/w.root x
def rate (x : ℝ) := w.p x/w.root x^2
def frequency (x : ℝ) := w.g x*(w.root x/ε-w.mark x*w.f x/(2*w.root x^2))
def signal (H : ℝ → ℝ → ℝ) (x : ℝ) := H (w.mark x) (w.rate x)
def oscillation (H : ℝ → ℝ → ℝ) (x : ℝ) := w.g x*w.root x*w.signal H x

theorem root_nn (x) : 0≤w.root x := Real.sqrt_nonneg _
theorem root_pos (x) (i : 0<w.square x) : 0<w.root x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr i)
theorem cr : Continuous w.root := w.cs.sqrt.sqrt
theorem root_sq (x) : w.root x^2=√(w.square x) := Real.sq_sqrt (Real.sqrt_nonneg _)
theorem fourth (x) : w.root x^4=w.square x := by
  rw [show 4=2*2 by rfl,pow_mul,w.root_sq,Real.sq_sqrt (w.s_nn x)]
theorem root_hi (x) : w.root x≤√(√(K^2+K^2)) := by
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  exact add_le_add (sq_le_sq.mpr ((w.ebd x).trans (le_abs_self _)))
    (sq_le_sq.mpr ((w.boundP x).trans (le_abs_self _)))

theorem radial (x) (i : 0<w.square x) :
    HasDerivAt w.root (w.g x*w.rate x*w.f x/(2*w.root x)) x := by
  convert! (((w.dS x).sqrt i.ne').sqrt (Real.sqrt_pos.mpr i).ne') using 1
  rw [rate,w.root_sq]
  unfold root
  ring

theorem mark_deriv (x) (p : 0<w.square x) :
    HasDerivAt w.mark (w.rate x*w.frequency x) x := by
  have i := w.root_pos x p
  have j := w.scale
  convert! (w.du x).div (w.radial x p) i.ne' using 1
  unfold frequency mark rate
  field_simp

theorem rate_deriv (x) (p : 0<w.square x) :
    HasDerivAt w.rate (-(w.mark x)^3/2*w.frequency x) x := by
  have i := w.root_pos x p
  have j := w.scale
  convert! (w.dp x).div ((w.radial x p).pow 2) (pow_ne_zero 2 i.ne') using 1
  unfold frequency mark rate bend
  norm_num
  field_simp
  have y := w.fourth x
  unfold square stress2 bend at y
  linear_combination -4*ε*w.g x*w.f x*y

theorem level (x) (p : 0<w.square x) :
    (w.mark x^2/2)^2+w.rate x^2=1 := by
  have i := w.root_pos x p
  unfold mark rate
  field_simp
  have z := w.fourth x
  unfold square stress2 bend at z
  linarith only [z]

theorem lift (x) (p : 0<w.square x) :
    ∃ φ : ℝ → ℝ,HasDerivAt φ (w.frequency x) x ∧
      ∀ᶠ y in 𝓝 x,w.mark y=orbit (φ y) ∧ w.rate y=momentum (φ y) := by
  obtain ⟨r,h,d⟩ := Metric.eventually_nhds_iff.mp (w.cs.continuousAt.eventually (lt_mem_nhds p))
  have u (y) (i : y∈Icc (x-r/2) (x+r/2)) : 0<w.square y :=
    d (by rw [Real.dist_eq,abs_lt];constructor <;> linarith only [i.1,i.2,h])
  refine local_lift (half_pos h) ?_ (fun _ i => w.level _ (u _ i))
    (fun _ i => w.mark_deriv _ (u _ i)) (fun _ i => w.rate_deriv _ (u _ i))
  have l (y) (i : y∈Icc (x-r/2) (x+r/2)) := w.root_pos y (u _ i)
  have m : ContinuousOn w.mark (Icc (x-r/2) (x+r/2)) :=
    w.cu.continuousOn.div w.cr.continuousOn (fun y i => (l y i).ne')
  exact w.cg.continuousOn.mul ((w.cr.continuousOn.div_const _).sub
    ((m.mul w.df.continuous.continuousOn).div
      (continuousOn_const.mul (w.cr.continuousOn.pow 2)) (fun y i => by
        have := l y i;positivity)))
end Axis

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.oval_value
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.phase_same
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.local_lift
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.lift
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.rate_deriv

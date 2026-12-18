import SolitonClassification.Pitch.Angular

/-! # Rescaling, periodic supports and the geometric pitch theorem -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b : ℝ} (z : Orbit a b)

def rescale (c : ℝ) (p : 0 < c) : Orbit (c^4*a) (c^4*b) where
  k x := c*z.k (c*x)
  v x := c^2*z.v (c*x)
  F x := c^3*z.F (c*x)
  G x := c^3*z.G (c*x)
  dk x := by
    apply (((z.dk (c*x)).comp x ((hasDerivAt_id' x).const_mul c)).const_mul c).congr_deriv
    ring
  dv x := by
    apply (((z.dv (c*x)).comp x ((hasDerivAt_id' x).const_mul c)).const_mul (c^2)).congr_deriv
    ring
  dF x := by
    apply (((z.dF (c*x)).comp x ((hasDerivAt_id' x).const_mul c)).const_mul (c^3)).congr_deriv
    ring
  dG x := by
    apply (((z.dG (c*x)).comp x ((hasDerivAt_id' x).const_mul c)).const_mul (c^3)).congr_deriv
    ring
  period := z.period/c
  pos := div_pos z.pos p
  pk x := by dsimp only;rw [mul_add,mul_div_cancel₀ _ p.ne',z.pk]
  pv x := by dsimp only;rw [mul_add,mul_div_cancel₀ _ p.ne',z.pv]
  pF x := by dsimp only;rw [mul_add,mul_div_cancel₀ _ p.ne',z.pF]
  pG x := by dsimp only;rw [mul_add,mul_div_cancel₀ _ p.ne',z.pG]
  moving := by
    obtain ⟨x,h⟩ := z.moving
    refine ⟨x/c,?_⟩
    rw [mul_div_cancel₀ _ p.ne']
    exact mul_ne_zero (pow_ne_zero _ p.ne') h

theorem rescale_S (c : ℝ) (p : 0 < c) (s) :
    (z.rescale c p).S s = c^4*z.S (c*s) := by
  simp only [S,u,rescale]
  ring

theorem stress_max : ∃ s, 0 < z.S s ∧ ∀ t, z.S t ≤ z.S s := by
  obtain ⟨s,m⟩ := peak (cont z.dS) z.periodic_S z.pos
  obtain ⟨x,h⟩ := z.moving
  have t : 0 < z.S x := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  exact ⟨s,t.trans_le (m x),m⟩

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

namespace Orbit
variable {a b : ℝ} (z : Orbit a b)

theorem choose_scale : ∃ c, ∃ p : 0 < c, (z.rescale c p).Normalized := by
  obtain ⟨s,e,u⟩ := z.stress_max
  let r := Real.sqrt (Real.sqrt (z.S s))
  have v : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr e)
  have d : r^4=z.S s := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    unfold r
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt e.le]
  let c := r⁻¹
  have l : 0 < c := inv_pos.mpr v
  have w : c^4*z.S s=1 := by rw [←d,←mul_pow,show c*r=1 by exact inv_mul_cancel₀ v.ne',one_pow]
  refine ⟨c,l,fun t => ?_,s/c,?_⟩
  · rw [rescale_S]
    exact (mul_le_mul_of_nonneg_left (u _) (by positivity : 0 ≤ c^4)).trans_eq w
  · rw [rescale_S,mul_div_cancel₀ _ l.ne',w]

include z in
theorem pitch (u : 0 ≤ a) : |b| ≤ 10^128*a := by
  obtain ⟨c,p,h⟩ := z.choose_scale
  have k := relative_rotation h (mul_nonneg (pow_pos p 4).le u)
  rw [abs_mul,abs_of_pos (pow_pos p 4)] at k
  apply le_of_mul_le_mul_left _ (pow_pos p 4)
  exact k.trans_eq (by ring)

end Orbit

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

variable {a b L : ℝ}

theorem nonconstant {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (h : ¬∃ u, ∀ x, f x=u) : ∃ s, g s ≠ 0 := by
  by_contra! c
  exact h ⟨f 0, fun x => is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun s => (d s).deriv.trans (c s)) x 0⟩

def ofSupport (z : PeriodicSupportProfile a b L) (p : 0 < L)
    (h : ¬∃ K, ∀ s, z.k s=K) : Orbit a b where
  k := z.k
  v := z.v
  F := z.force
  G t := a*z.q t-b*z.p t
  dk := z.dk
  dv t := by
    apply (z.dv t).congr_deriv
    unfold PeriodicSupportProfile.force;ring
  dF t := by
    apply (((z.dp t).const_mul (-a)).sub ((z.dq t).const_mul b)).congr_deriv
    ring
  dG t := by
    apply (((z.dq t).const_mul a).sub ((z.dp t).const_mul b)).congr_deriv
    unfold PeriodicSupportProfile.force;ring
  period := L
  pos := p
  pk := z.periodic_k
  pv := z.periodic_v
  pF s := by simp only [PeriodicSupportProfile.force,z.periodic_p s,z.periodic_q s]
  pG s := by simp only [z.periodic_p s,z.periodic_q s]
  moving := nonconstant z.dk h

theorem support_pitch (z : PeriodicSupportProfile a b L) (p : 0 < L)
    (h : ¬∃ K, ∀ s, z.k s=K) :
    0 < a ∧ |b| ≤ 10^128*a := by
  have t := z.dilation_pos p
  exact ⟨t,(ofSupport z p h).pitch t.le⟩

end ClosedSimilarity.Pitch

namespace ClosedSimilarity.Pitch

/-- Explicit universal bound on angular velocity relative to dilation.
The equation permits translations and arbitrary multiple covers. The circle
alternative is necessary because rotation about the center is tangential. -/
theorem universal_pitch (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀ s,c.positionForce s = -a*c.normalSupport s - b*c.tangentSupport s +
      vx*c.ty s - vy*c.tx s) :
    0 < a ∧
    ((∃ (K : ℝ) (O Z : ℂ), K ≠ 0 ∧ K^4 = 2*a ∧ Z ≠ 0 ∧ (∀ s,c.k s = K) ∧
      ∀ s : ℝ, (c.x s : ℂ) + (c.y s : ℂ)*Complex.I =
        O + Z * Complex.exp (((K*s : ℝ) : ℂ)*Complex.I)) ∨
    (|b| ≤ 10^128*a ∧ ∃ s, c.k s = 0)) := by
  obtain ⟨p,r,e⟩ := Threshold.closed_curve c a b vx vy law
  refine ⟨p,?_⟩
  rcases e with t|⟨⟨s,_,l⟩,⟨t,_,u⟩,_⟩
  · exact Or.inl t
  right
  obtain ⟨z,h⟩ := c.exists_centered_profile_with_curvature a b vx vy law
  have n : ¬∃ K, ∀ x, z.k x=K := by
    rintro ⟨K,w⟩
    rw [←h] at r l u
    rw [w] at l u
    linarith
  refine ⟨(support_pitch z c.period_pos n).2,?_⟩
  have d : Continuous c.k := by rw [←h];exact z.continuous_k
  obtain ⟨v,_,i⟩ := intermediate_value_uIcc (a:=s) (b:=t) d.continuousOn
    (show 0 ∈ uIcc (c.k s) (c.k t) from
      ⟨min_le_of_left_le (by linarith),le_max_of_le_right (by linarith)⟩)
  exact ⟨v,i⟩

end ClosedSimilarity.Pitch

#print axioms ClosedSimilarity.Pitch.Orbit.rescale_S
#print axioms ClosedSimilarity.Pitch.Orbit.stress_max
#print axioms ClosedSimilarity.Pitch.Orbit.pitch
#print axioms ClosedSimilarity.Pitch.support_pitch
#print axioms ClosedSimilarity.Pitch.universal_pitch

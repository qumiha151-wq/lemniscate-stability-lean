import SolitonClassification.Radius.Geometry

/-! # Sharp normalized dilation bound and the three geometric maxima. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

theorem normalized_dilation (n : z.Normalized) (i : 0 ≤ a) : a ≤ 2 := by
  have d (s) := (z.dD s).sub ((z.dG s).const_mul 2)
  have p : Function.Periodic (z.D - fun t => 2*z.G t) z.period :=
    fun s => by simp only [Pi.sub_apply,z.periodic_D s,z.pG s]
  obtain ⟨s,q⟩ := peak (cont d) p z.pos
  have e : IsLocalMax (z.D - fun t => 2*z.G t) s := Eventually.of_forall q
  have t := e.hasDerivAt_eq_zero (d s)
  nlinarith [n.u_le s,n.k2 s,sq_nonneg (z.k s-z.F s)]

def B := 1000/constants.d^3
theorem B_large : 1000 ≤ B := by
  unfold B
  rw [le_div_iff₀ (pow_pos constants.dp 3)]
  linarith [show constants.d^3 ≤ 1 from pow_le_one₀ constants.dp.le constants.one]
theorem B_pos : 0 < B := by linarith [B_large]

theorem uniform_force (n : z.Normalized) (i : 0 < a) (s) : z.R s ≤ B := by
  have j := force_upper (H:=1) i (z:=z) (fun s => by nlinarith [size_sq z s,n.le s]) s
  have q := normalized_dilation n i.le
  have e := n.absolute_rotation i.le
  unfold B
  rw [le_div_iff₀ (pow_pos constants.dp 3)]
  linarith

theorem uniform_acceleration (n : z.Normalized) (i : 0 < a) (s) :
    |z.F s-z.k s^3/2| ≤ 2*B := by
  have t := uniform_force n i s
  unfold Orbit.R at t
  have f : |z.F s| ≤ B := by nlinarith [sq_abs (z.F s),sq_nonneg (z.G s),B_large]
  have k : |z.k s^3| ≤ 2^3 := by
    rw [←Real.norm_eq_abs,norm_pow,Real.norm_eq_abs]
    gcongr;exact n.k_le s
  rw [abs_le]
  constructor <;> linarith [abs_le.mp f,abs_le.mp k,B_large]

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

def length := 1/(8*B)
theorem length_pos : 0 < length := by unfold length;have := B_pos;positivity
theorem length_eq : 8*B*length=1 := mul_div_cancel₀ _ (by linarith [B_pos] : 8*B≠0)
theorem length_small : length ≤ 1 := by nlinarith [B_large,length_pos,length_eq]

def fraction := (length/8)^2

theorem fraction_pos : 0 < fraction := sq_pos_of_pos (div_pos length_pos (by norm_num))
theorem fraction_small : fraction ≤ 1 := by unfold fraction;nlinarith [length_small,length_pos]

theorem excursion (n : z.Normalized) (i : 0 < a) : ∃ t, fraction ≤ z.k t^2 := by
  obtain ⟨s,h⟩ := n.attains
  by_cases l : 1 ≤ z.k s^2
  · exact ⟨s,fraction_small.trans l⟩
  have v : 1/2 ≤ |z.v s| := by
    unfold Orbit.S Orbit.u at h
    nlinarith [sq_nonneg (z.k s),sq_abs (z.v s),abs_nonneg (z.v s)]
  obtain ⟨t,m,e⟩ := secant z.dk (show s < s+length by linarith [length_pos])
  have d := oscillation z.dv m.1.le (q:=2*B) (fun t _ => uniform_acceleration n i t)
  have q : 1/4 ≤ |z.v t| := by
    have k := abs_sub (z.v t) (z.v t-z.v s)
    rw [sub_sub_cancel] at k
    linarith [mul_lt_mul_of_pos_left m.2 B_pos,length_eq]
  have u := abs_sub (z.k (s+length)) (z.k s)
  rw [e,abs_mul,add_sub_cancel_left,abs_of_pos length_pos] at u
  have j : length/8 ≤ |z.k (s+length)| ∨ length/8 ≤ |z.k s| := by
    by_contra! g
    linarith [mul_le_mul_of_nonneg_right q length_pos.le]
  rcases j with p|p
  · exact ⟨s+length,by unfold fraction;nlinarith [sq_abs (z.k (s+length)),length_pos]⟩
  exact ⟨s,by unfold fraction;nlinarith [sq_abs (z.k s),length_pos]⟩

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

theorem curvature_peak (i : 0 < a) (cap : ∀ s,z.k s^2 ≤ z.k t^2) (s) :
    fraction * size z s ≤ z.k t^2 := by
  obtain ⟨c,p,m⟩ := z.choose_scale
  obtain ⟨x,e⟩ := excursion m (mul_pos (pow_pos p 4) i)
  change fraction ≤ (c*z.k (c*x))^2 at e
  rw [mul_pow] at e
  have u : size (z.rescale c p) (s/c) ≤ 1 := by
    nlinarith [size_sq (z.rescale c p) (s/c),m.le (s/c)]
  rw [scaled_size,mul_div_cancel₀ _ p.ne'] at u
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
  linarith [mul_le_mul_of_nonneg_left u fraction_pos.le,
    mul_le_mul_of_nonneg_left (cap (c*x)) (sq_nonneg c)]

theorem support_curvature {L} (y : PeriodicSupportProfile a b L) (p : 0 < L) :
    ∃ t, (∀ s, y.k s^2 ≤ y.k t^2) ∧ (∀ s, fraction*magnitude y s ≤ y.k t^2) ∧
      (∀ s, y.k s^2 ≤ 2*magnitude y s) := by
  obtain ⟨t,r⟩ := peak (f:=fun x => y.k x^2) (by have := y.continuous_k;fun_prop)
    (L:=L) (fun x => by simp only [y.periodic_k x]) p
  refine ⟨t,r,?_,?_⟩
  · by_cases n : ∃ K, ∀ s,y.k s=K
    · obtain ⟨K,e⟩ := n
      intro u
      have d : y.v u = 0 := (y.dk u).unique (by rw [funext e];exact hasDerivAt_const u K)
      rw [magnitude,d,e,e,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq (by positivity)]
      nlinarith [fraction_small]
    exact curvature_peak (z:=ofSupport y p n) (t:=t) (y.dilation_pos p) r
  intro s
  unfold magnitude
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (y.k s^2/2)^2+y.v s^2),
    Real.sqrt_nonneg ((y.k s^2/2)^2+y.v s^2),sq_nonneg (y.v s)]

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

theorem geometric_curvature (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀ s,c.positionForce s = -a*c.normalSupport s - b*c.tangentSupport s +
      vx*c.ty s - vy*c.tx s) :
    ∃ t, (∀ s,c.k s^2 ≤ c.k t^2) ∧ (∀ s,fraction*stress c s ≤ c.k t^2) ∧
      (∀ s,c.k s^2 ≤ 2*stress c s) := by
  obtain ⟨y,h⟩ := c.exists_centered_profile_with_curvature a b vx vy law
  have v : y.v = c.v := funext fun s =>
    (show HasDerivAt c.k (y.v s) s by rw [←h];exact y.dk s).unique (c.dk s)
  have m := support_curvature y c.period_pos
  simp only [magnitude,h,v] at m
  exact m

end ClosedSimilarity.Radius

namespace ClosedSimilarity.Radius

variable {a b H x h t s : ℝ} {p : Parameters} {z : Orbit a b}

/-- Simultaneous two-sided comparison at the three (possibly different)
maximizers. The constants do not depend on the profile, period or cover. -/
theorem three_maxima (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀ s,c.positionForce s = -a*c.normalSupport s - b*c.tangentSupport s +
      vx*c.ty s - vy*c.tx s) :
    let r := squareRadius c (centerX a b vx vy) (centerY a b vx vy)
    0 < a ∧ 0 < lower ∧ 0 < fraction ∧
    ∃ x t m, (∀ s, r s ≤ r x) ∧ (∀ s, stress c s ≤ stress c t) ∧
      (∀ s,c.k s^2 ≤ c.k m^2) ∧
      lower*a*r x ≤ stress c t ∧ stress c t ≤ upper*a*r x ∧
      fraction*stress c t ≤ c.k m^2 ∧ c.k m^2 ≤ 2*stress c t := by
  obtain ⟨i,x,t,j,k,l,u⟩ := geometric c a b vx vy law
  obtain ⟨m,h,d,e⟩ := geometric_curvature c a b vx vy law
  exact ⟨i,lower_pos,fraction_pos,x,t,m,j,k,h,l,u,d t,by linarith [e m,k m]⟩

end ClosedSimilarity.Radius

#print axioms ClosedSimilarity.Radius.normalized_dilation
#print axioms ClosedSimilarity.Radius.uniform_force
#print axioms ClosedSimilarity.Radius.excursion
#print axioms ClosedSimilarity.Radius.curvature_peak
#print axioms ClosedSimilarity.Radius.support_curvature
#print axioms ClosedSimilarity.Radius.geometric_curvature
#print axioms ClosedSimilarity.Radius.three_maxima

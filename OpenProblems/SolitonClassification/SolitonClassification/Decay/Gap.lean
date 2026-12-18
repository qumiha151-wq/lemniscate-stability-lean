import SolitonClassification.Decay.Period

/-! # Cubic angular bound, improved linear bound and rescaling. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open ClosedSimilarity.Pitch ClosedSimilarity.Radius
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Decay

def cubic := (10^7*(1000*Radius.B^3))^3*(10^12*Radius.B)
def linear := (10:ℝ)^7*1500*Radius.B
theorem cubic_pos : 0 < cubic := by have := Radius.B_pos;unfold cubic;positivity
theorem linear_pos : 0 < linear := by have := Radius.B_pos;unfold linear;positivity

namespace Track
variable {w α θ δ : ℝ} (z : Track w α θ)

include z in
theorem gap : (θ*α)^3 ≤ cubic*w := by
  let τ := g α θ/(1000*Radius.B^3)
  have b := Radius.B_pos
  have j : 0 < τ := div_pos z.gp (by positivity)
  have e : τ*(1000*Radius.B^3)=g α θ := div_mul_cancel₀ _ (by positivity)
  have r : 1 ≤ 1000*Radius.B^3 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) Radius.B_large 3]
  have i : τ ≤ g α θ := by nlinarith
  have u : τ^3 ≤ 10^12*w*Radius.B := by
    by_contra! h
    have m : z.Scale τ := ⟨j,i,h.le⟩
    obtain ⟨s,t⟩ := z.top
    linarith [m.loss (s:=s) t,z.gp]
  have q : θ*α=τ*(10^7*(1000*Radius.B^3)) := by unfold g at e;linarith
  rw [q,mul_pow]
  unfold cubic
  linarith [mul_le_mul_of_nonneg_right u
    (show 0 ≤ (10^7*(1000*Radius.B^3))^3 by positivity)]
end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

namespace Track
variable {w α θ τ s t : ℝ} (z : Track w α θ)

theorem W_periodic : Function.Periodic z.W z.period := by
  intro s
  have j := z.total_periodic 0 s
  simpa only [total,zero_mul,add_zero] using j

theorem interior {δ : ℝ} (d : 0 < δ) (l : ∀ t, δ^4 ≤ z.S t) :
    θ*α*δ^3 ≤ linear*w := by
  have t (s) : δ ≤ z.h s := by
    by_contra! h
    have i := pow_lt_pow_left₀ h (z.hnn s) (by decide : (4:ℕ)≠0)
    rw [z.h4] at i
    exact i.not_ge (l s)
  have i (s) := z.dW (d.trans_le (t s))
  obtain ⟨s,q⟩ := peak (cont i) z.W_periodic z.pos
  have v : IsLocalMax z.W s := Eventually.of_forall q
  have p := d.trans_le (t s)
  have y := z.Yp p
  have x := v.hasDerivAt_eq_zero (i s)
  have a : z.Ws s=0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp x).resolve_right p.ne')).resolve_left z.wp.ne'
  have j : g α θ*z.Y s^2 ≤ 1500*z.remainder s :=
    by linarith [z.Ws_bound p,mul_pos z.gp (sq_pos_of_pos y)]
  rw [remainder,←mul_div_assoc,le_div_iff₀ (pow_pos p 3)] at j
  have r : g α θ*δ^3 ≤ 1500*w*Radius.B := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos y)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le (t s) 3)
      (mul_pos z.gp (sq_pos_of_pos y)).le,
      mul_le_mul_of_nonneg_left (z.YB s) (mul_pos z.wp (sq_pos_of_pos y)).le]
  unfold g at r
  unfold linear
  linarith

end Track

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

variable {a b L w δ : ℝ} {z : Orbit a b}

theorem rescaled_force (n : z.Normalized) (p : 0 < a) (q : 0 < b) (e : w^2=a+b) (s) :
    (z.F s/w)^2+(z.G s/w)^2 ≤ Radius.B := by
  have c : ∀ s, size z s ≤ 1 := fun s => by nlinarith [size_sq z s, n.le s]
  have j := Radius.force_upper p c s
  rw [abs_of_pos q] at j
  rw [div_pow,div_pow,←add_div,e,div_le_iff₀ (add_pos p q),Radius.B,div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos Radius.constants.dp 3)]
  unfold Orbit.R at j
  linarith

def track (n : z.Normalized) (p : 0 < a) (q : 0 < b) (i : 0 < w) (e : w^2=a+b) :
    Track w (a/(a+b)) (b/(a+b)) where
  k := z.k
  v := z.v
  F s := z.F s/w
  G s := z.G s/w
  dk := z.dk
  dv s := by rw [mul_div_cancel₀ _ i.ne'];exact z.dv s
  dF s := by
    apply ((z.dF s).div_const w).congr_deriv
    rw [←e]
    field_simp
  dG s := by
    apply ((z.dG s).div_const w).congr_deriv
    rw [←e]
    field_simp
  period := z.period
  pos := z.pos
  pk := z.pk
  pv := z.pv
  pF s := by simp only [z.pF s]
  pG s := by simp only [z.pG s]
  wp := i
  ap := div_pos p (add_pos p q)
  tp := div_pos q (add_pos p q)
  sum := by rw [←add_div,div_self (add_pos p q).ne']
  cap := n.le
  top := n.attains
  bound := rescaled_force n p q e

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

variable {a b L w δ : ℝ} {z : Orbit a b}

def N := (1:ℝ)+10^128
def K := (N^2)^6 * cubic^2*N
def J := (N^2)^2 * linear^2*N
theorem N_pos : 0 < N := by unfold N;positivity
theorem K_pos : 0 < K := by have := N_pos;have := cubic_pos;unfold K;positivity
theorem J_pos : 0 < J := by have := N_pos;have := linear_pos;unfold J;positivity

theorem compare (p : 0 < a) (q : 0 < b) (c : a+b ≤ N*a) :
    b/a ≤ N^2*(b/(a+b)*(a/(a+b))) := by
  have r := add_pos p q
  have i := pow_le_pow_left₀ r.le c 2
  field_simp
  linarith

def Limits (a r : ℝ) (S : ℝ → ℝ) : Prop :=
  r^6 ≤ K*a ∧ ∀ δ, 0 < δ → (∀ s, δ^4 ≤ S s) → r^2*δ^6 ≤ J*a

theorem positive (n : z.Normalized) (p : 0 < a) (q : 0 < b) :
    Limits a (b/a) z.S := by
  let w := √(a+b)
  have i := add_pos p q
  have e : w^2=a+b := Real.sq_sqrt i.le
  have j : 0 < w := Real.sqrt_pos.mpr i
  have c : a+b ≤ N*a := by unfold N;linarith [z.pitch p.le,le_abs_self b]
  let t := track n p q j e
  have l := compare p q c
  have u := mul_pos (div_pos q i) (div_pos p i)
  have v := div_pos q p
  constructor
  · have h := pow_le_pow_left₀ (pow_pos u 3).le t.gap 2
    rw [←pow_mul,mul_pow cubic,e] at h
    have r := pow_le_pow_left₀ v.le l 6
    rw [mul_pow] at r
    unfold K
    exact r.trans ((mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left c (sq_nonneg cubic))) (by positivity)).trans_eq (by ring))
  intro δ d g
  have h := pow_le_pow_left₀ (mul_pos u (pow_pos d 3)).le (t.interior d g) 2
  rw [mul_pow,←pow_mul,mul_pow linear,e] at h
  have r := pow_le_pow_left₀ v.le l 2
  rw [mul_pow] at r
  unfold J
  apply (mul_le_mul_of_nonneg_right r (pow_pos d 6).le).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left c (sq_nonneg linear))) (by positivity)).trans_eq (by ring)

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

variable {a b L w δ : ℝ} {z : Orbit a b}

theorem absolute (n : z.Normalized) (p : 0 < a) : Limits a (|b|/a) z.S := by
  rcases lt_trichotomy 0 b with t|t|t
  · rw [abs_of_pos t]
    exact positive n p t
  · subst b
    simp only [Limits,abs_zero,zero_div,zero_pow (by decide : (6:ℕ)≠0),
      zero_pow (by decide : (2:ℕ)≠0),zero_mul]
    exact ⟨(mul_pos K_pos p).le,fun _ _ _ => (mul_pos J_pos p).le⟩
  rw [abs_of_neg t]
  obtain ⟨h,k⟩ := positive n.backward p (neg_pos.mpr t)
  exact ⟨h,fun δ d l => k δ d (fun s => by rw [Orbit.backward_S]; exact l _)⟩

def pinched (S : ℝ → ℝ) (δ : ℝ) := ∀ x y, δ^4*S x ≤ S y
def Estimates (a b : ℝ) (S : ℝ → ℝ) : Prop :=
  (∀ s, (|b|/a)^6*S s ≤ K*a) ∧
  (∀ δ, 0 < δ → pinched S δ → ∀ s,(|b|/a)^2*δ^6*S s ≤ J*a)

theorem rescale_pinched {c : ℝ} (u : 0 < c) (m : (z.rescale c u).Normalized)
    (l : pinched z.S δ) (s) : δ^4 ≤ (z.rescale c u).S s := by
  obtain ⟨x,h⟩ := m.attains
  rw [Orbit.rescale_S] at h ⊢
  linarith [mul_le_mul_of_nonneg_left (l (c*x) (c*s)) (pow_pos u 4).le,
    congrArg (δ^4 * ·) h]

end ClosedSimilarity.Decay

namespace ClosedSimilarity.Decay

variable {a b L w δ : ℝ} {z : Orbit a b}

theorem orbit (p : 0 < a) (z : Orbit a b) : Estimates a b z.S := by
  obtain ⟨c,u,m⟩ := z.choose_scale
  have q := pow_pos u 4
  have j := absolute m (mul_pos q p)
  rw [abs_mul,abs_of_pos q,mul_div_mul_left _ _ q.ne'] at j
  have k (s) : c^4*z.S s ≤ 1 := by
    have h := m.le (s/c)
    rw [Orbit.rescale_S,mul_div_cancel₀ _ u.ne'] at h
    exact h
  constructor
  · intro s
    apply le_of_mul_le_mul_left _ q
    linarith [mul_le_mul_of_nonneg_left (k s) (show 0 ≤ (|b|/a)^6 by positivity),j.1]
  intro δ d l s
  apply le_of_mul_le_mul_left _ q
  have h := j.2 δ d (rescale_pinched u m l)
  linarith [mul_le_mul_of_nonneg_left (k s) (show 0 ≤ (|b|/a)^2*δ^6 by positivity)]

/-- Quantitative decay of pitch at high stress for periodic support data.
No condition on the total turning or a chosen support period. -/
theorem on_support (y : PeriodicSupportProfile a b L) (q : 0 < L)
    (n : ¬∃ K, ∀ s, y.k s = K) :
    Estimates a b (fun s => (y.k s^2/2)^2+y.v s^2) :=
  orbit (y.dilation_pos q) (ofSupport y q n)

end ClosedSimilarity.Decay

#print axioms ClosedSimilarity.Decay.cubic_pos
#print axioms ClosedSimilarity.Decay.Track.gap
#print axioms ClosedSimilarity.Decay.Track.interior
#print axioms ClosedSimilarity.Decay.rescaled_force
#print axioms ClosedSimilarity.Decay.track
#print axioms ClosedSimilarity.Decay.compare
#print axioms ClosedSimilarity.Decay.positive
#print axioms ClosedSimilarity.Decay.absolute
#print axioms ClosedSimilarity.Decay.rescale_pinched
#print axioms ClosedSimilarity.Decay.orbit
#print axioms ClosedSimilarity.Decay.on_support

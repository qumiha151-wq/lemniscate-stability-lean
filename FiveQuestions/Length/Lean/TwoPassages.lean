module

public import Passage
import all Passage

/-! A single choice of barrier for two successive passages in either
direction, including arbitrarily large intermediate overshoots. -/
public noncomputable section
open Set MeasureTheory FiveQuestions.Passage
namespace FiveQuestions.TwoPassages

theorem params {a T : ℝ} (h : 8 ≤ T) (e : a*T = 10) :
    0 < a ∧ a ≤ 5/4 ∧ 0 ≤ coeff a ∧ coeff a ≤ 25/64 := by
  have ha : 0 < a := lt_of_not_ge fun x => by
    linarith only [e,mul_nonpos_of_nonpos_of_nonneg x (show 0 ≤ T by linarith)]
  have hb : a ≤ 5/4 := by linarith only [e,mul_le_mul_of_nonneg_left h ha.le]
  exact ⟨ha,hb,by unfold coeff; positivity,by unfold coeff; nlinarith only [ha,hb]⟩

theorem right {a T V : ℝ} (h : 8 ≤ T) (e : a*T = 10) (hv : V = 9*T/16) :
    0 ≤ margin a V := by
  obtain ⟨ha,hb,hc,hd⟩ := params h e
  have he : a*V = 45/8 := by rw [hv]; linarith only [e]
  have eq : coeff a*V^2 = 2025/256 := by
    unfold coeff
    linarith only [congrArg (fun z : ℝ => (a*V+45/8)*z) he]
  have hf : coeff a*V ≤ 225/128 := by
    unfold coeff
    linarith only [congrArg (fun z : ℝ => a*z) he,hb]
  have ht : (coeff a)^2 ≤ (25/64 : ℝ)^2 := by gcongr
  unfold margin
  linarith only [hv,h,eq,hf,hd,ht]

theorem high_level {a T V : ℝ} (h : 8 ≤ T) (e : a*T = 10) (hv : V = 9*T/16)
    (p : ℝ) : 14*T ≤ psi a V p := by
  obtain ⟨ha,_,hc,_⟩ := params h e
  have hl : 19*T/8 ≤ V^2-1 := by
    rw [hv]
    linarith only [h,sq_nonneg (T-8)]
  have hh : (19*T/8)^2 ≤ (V^2-1)^2 :=
    pow_le_pow_left₀ (by linarith) hl _
  have hs : (19*T/8)^2/4 ≤ (p+a*(V-1)/8)^2 +
      (V-1)^2*((V^2+2*V+2)/4 + coeff a/16) := by
    linarith only [hh,sq_nonneg (p+a*(V-1)/8),sq_nonneg (V-1),
      mul_nonneg (sq_nonneg (V-1)) hc]
  rw [wall]
  linarith only [mul_le_mul_of_nonneg_left hs ha.le,
    congrArg (fun z : ℝ => z*T) e,h]

theorem low_level {a T q : ℝ} (h : 8 ≤ T) (e : a*T = 10)
    (hq : 0 ≤ q) (hbq : q ≤ T) : psi a 0 q ≤ 14*T := by
  obtain ⟨ha,hb,hc,hd⟩ := params h e
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hbq 2) ha.le
  unfold psi
  linarith only [hh,congrArg (fun z : ℝ => z*T) e,h,hb,
    mul_nonneg hc hq,mul_le_mul_of_nonneg_left hd ha.le]

theorem clipped {u p f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hu : Continuous u) (hp : Continuous p) (hf : Continuous f)
    (hi : ∀ x ∈ Icc s t, -(1/2) ≤ u x ∧ HasDerivAt u (p x) x ∧
      HasDerivAt p ((f x-u x^3)/2) x)
    (hz : u s = 0)
    {a v : ℝ} (ha : 0 < a) (hb : a ≤ 15/8) (hg : 0 ≤ margin a v)
    (hw : ∀ y, psi a 0 (p s) ≤ psi a v y)
    (ht : u t < v) :
    psi a 0 (p s) - psi a (u t) (p t) ≤ ∫ x in s..t, cost (u x) (f x) := by
  obtain ⟨r,hr,hr',hmax⟩ := last_level hu hst ht
  have hψ : psi a 0 (p s) ≤ psi a (u r) (p r) := by
    rcases hr' with eq|eq
    · rw [eq,hz]
    · rw [eq]
      exact hw _
  have hc : Continuous (fun x => cost (u x) (f x)) := by
    unfold cost
    exact ((hf.sub ((hu.add continuous_const).div_const _)).pow _).add
      (((hu.sub continuous_const).pow _).mul (hu.add continuous_const))
  have hd : Continuous (fun x => rate a (u x) (p x) (f x)) := by
    unfold rate
    exact ((((continuous_const.mul hp).mul (hf.sub
      ((hu.add continuous_const).div_const _))).add
      ((continuous_const.mul (hu.sub continuous_const) |>.mul hp).div_const _))).add
        (continuous_const.mul ((hp.pow _).add
          (((hu.sub continuous_const).mul (hf.sub (hu.pow _))).div_const _)))
  have he (x : ℝ) (hx : x ∈ Icc r t) : x ∈ Icc s t := ⟨hr.1.trans hx.1,hx.2⟩
  have hder (x : ℝ) (hx : x ∈ uIcc r t) :
      HasDerivAt (fun y => psi a (u y) (p y)) (rate a (u x) (p x) (f x)) x := by
    rw [uIcc_of_le hr.2] at hx
    exact derivative (hi x (he x hx)).2.1 (hi x (he x hx)).2.2 a
  have h₁ := intervalIntegral.integral_nonneg (μ := volume) hr.2 (f := fun x =>
      cost (u x) (f x) + rate a (u x) (p x) (f x)) (by
    intro x hx
    rw [square]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (inside (hi x (he x hx)).1 (hmax x hx) (left ha hb) hg)))
  rw [intervalIntegral.integral_add (hc.intervalIntegrable r t) (hd.intervalIntegrable r t),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hd.intervalIntegrable r t)] at h₁
  have h₂ := intervalIntegral.integral_nonneg (μ := volume) hr.1 (f := fun x => cost (u x) (f x))
    (by
      intro x hx
      exact le_trans (by positivity) (control (hi x ⟨hx.1,hx.2.trans hr.2⟩).1 (f x)))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable s r)
      (hc.intervalIntegrable r t)]
  linarith only [h₁,h₂,hψ]

theorem from_zero {u p f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hu : Continuous u) (hp : Continuous p) (hf : Continuous f)
    (hi : ∀ x ∈ Icc s t, -(1/2) ≤ u x ∧ HasDerivAt u (p x) x ∧
      HasDerivAt p ((f x-u x^3)/2) x)
    (hz : u s = 0)
    {a T : ℝ} (h : 8 ≤ T) (e : a*T = 10) (hn : 0 ≤ p s) (hbq : p s ≤ T)
    (ht : u t < 9*T/16) :
    psi a 0 (p s) - psi a (u t) (p t) ≤ ∫ x in s..t, cost (u x) (f x) := by
  obtain ⟨ha,hb',_,_⟩ := params h e
  have hb : a ≤ 15/8 := by linarith
  exact clipped hst hu hp hf hi hz ha hb (right h e rfl)
    (fun y => (low_level h e hn hbq).trans (high_level h e rfl y)) ht

def bound (a R : ℝ) := a*R^2 - 3*coeff a*R + a*(1/2 + coeff a/8)

theorem two {p q R a X Y : ℝ} (hr : R = max p q) (hp : 0 ≤ p) (ha : 0 < a)
    (hx : psi a 0 p ≤ X) (hy : psi a 0 q - psi a 0 (-p) ≤ Y) (hn : 0 ≤ Y) :
    bound a R ≤ X+Y := by
  have hd : 0 ≤ coeff a := by unfold coeff; positivity
  unfold psi at hx hy
  unfold bound
  rcases le_total q p with h|h
  · rw [hr,max_eq_left h]
    linarith only [hx,hn,mul_nonneg hd hp]
  · rw [hr,max_eq_right h]
    linarith only [hx,hy,mul_le_mul_of_nonneg_left h hd]

theorem exclude_large {p q R b a X Y : ℝ} (hr : R = max p q) (hp : 0 ≤ p)
    (hb : -(3/8) ≤ b) (h : 8 ≤ R) (e : a*R = 10)
    (hx : psi a 0 p ≤ X) (hy : psi a 0 q - psi a 0 (-p) ≤ Y) (hn : 0 ≤ Y)
    (cap : X+Y ≤ 4*p+4*q+3-8*b) : False := by
  obtain ⟨ha,_,hc,hd⟩ := params h e
  have ht := two hr hp ha hx hy hn
  have h1 : p ≤ R := by rw [hr]; exact le_max_left _ _
  have h2 : q ≤ R := by rw [hr]; exact le_max_right _ _
  unfold bound at ht
  linarith only [h1,h2,hb,cap,ht,ha,h,mul_nonneg ha.le hc,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ R by linarith only [h]),
    congrArg (fun z : ℝ => z*R) e]

theorem expense {p q R L : ℝ} (hp : p ≤ R) (hq : q ≤ R) (h : bound (5/4) R ≤ L) :
    -10 < L-4*p-2*q := by
  unfold bound coeff at h
  linarith only [h,hp,hq,sq_nonneg (R-459/160)]

theorem pitch {p q r b L M : ℝ} (h : -10 < L-4*p-2*q)
    (j : -10 < M-4*r-2*q) (balance : L+M = 4*(p+q+r)-8*b) : b < 5/2 := by
  linarith only [h,j,balance]

theorem prior {p q R b X C : ℝ} (hp : p ≤ R) (hq : q ≤ R)
    (h : bound (5/4) R ≤ X + C)
    (cap : X ≤ 4*p+4*q+3-8*b) :
    0 < C + 20 - 8*b := by
  unfold bound coeff at h
  linarith only [h,hp,hq,cap,sq_nonneg (R-587/160)]

theorem central {q b Y C : ℝ} (h : psi (5/4) 0 q ≤ Y + C)
    (cap : Y ≤ 4*q+3-8*b) :
    0 < C + 25/4 - 8*b := by
  unfold psi coeff at h
  linarith only [h,cap,sq_nonneg (q-281/160)]
/-- Five-switch version. -/
theorem five_params {a T : ℝ} (h : 12 ≤ T) (e : a*T = 12) :
    0 < a ∧ a ≤ 1 ∧ 0 ≤ coeff a ∧ coeff a ≤ 1/4 := by
  have ha : 0 < a := lt_of_not_ge fun x => by
    linarith only [e,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ T by linarith) x]
  have hb : a ≤ 1 := by linarith only [e,mul_le_mul_of_nonneg_left h ha.le]
  exact ⟨ha,hb,by unfold coeff; positivity,by unfold coeff; nlinarith only [ha,hb]⟩

theorem five_right {a T V : ℝ} (h : 12 ≤ T) (e : a*T = 12) (hv : V = T/2) :
    0 ≤ margin a V := by
  obtain ⟨_,hb,hc,hd⟩ := five_params h e
  have he : a*V = 6 := by rw [hv]; linarith only [e]
  have eq : coeff a*V^2 = 9 := by
    unfold coeff
    linarith only [congrArg (fun z : ℝ => (a*V+6)*z) he]
  have hf : coeff a*V ≤ 3/2 := by
    unfold coeff
    linarith only [congrArg (fun z : ℝ => a*z) he,hb]
  have ht : (coeff a)^2 ≤ (1/4 : ℝ)^2 := by gcongr
  unfold margin
  linarith only [hv,h,eq,hf,hd,ht]

theorem five_wall {a T V q : ℝ} (h : 12 ≤ T) (e : a*T = 12) (hv : V = T/2)
    (hq : 0 ≤ q) (hbq : q ≤ T) (p : ℝ) : psi a 0 q ≤ psi a V p := by
  obtain ⟨ha,hb,hc,hd⟩ := five_params h e
  have hl : 5*T/2 ≤ V^2-1 := by
    rw [hv]
    linarith only [h,sq_nonneg (T-12)]
  have hh : (5*T/2)^2 ≤ (V^2-1)^2 :=
    pow_le_pow_left₀ (by linarith) hl _
  have hs : (5*T/2)^2/4 ≤ (p+a*(V-1)/8)^2 +
      (V-1)^2*((V^2+2*V+2)/4 + coeff a/16) := by
    linarith only [hh,sq_nonneg (p+a*(V-1)/8),sq_nonneg (V-1),
      mul_nonneg (sq_nonneg (V-1)) hc]
  have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hbq 2) ha.le
  rw [wall a V]
  unfold psi
  linarith only [hh',congrArg (fun z : ℝ => z*T) e,h,hb,
    mul_nonneg hc hq,mul_le_mul_of_nonneg_left hd ha.le,mul_le_mul_of_nonneg_left hs ha.le]

theorem accumulate (a : ℝ) (p X : ℕ → ℝ) (n : ℕ)
    (initial : psi a 0 (p 0) ≤ X 0)
    (step : ∀ i < n, psi a 0 (p (i+1)) - psi a 0 (-(p i)) ≤ X (i+1)-X i) :
    psi a 0 (p n) ≤ X n + 2*coeff a*∑ i ∈ Finset.range n, p i := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have g := step n (Nat.lt_succ_self _)
    unfold psi at *
    linarith only [g,h]

theorem five_speeds {b S X R a : ℝ}
    (hb : 0 ≤ b) (hs : S ≤ 5*R) (hr : 12 ≤ R) (he : a*R = 12)
    (h : 2*psi a 0 R ≤ X + 2*coeff a*(S-R))
    (bal : X = 4*S-8*b) : False := by
  obtain ⟨ha,_,hc,hd⟩ := five_params hr he
  have cm : coeff a*S ≤ 5*R/4 := by
    linarith only [mul_le_mul_of_nonneg_left hs hc,
      mul_le_mul_of_nonneg_right hd (show 0 ≤ R by linarith)]
  unfold psi at h
  linarith only [hb,hs,hr,ha,bal,cm,h,mul_nonneg ha.le hc,
     congrArg (fun z : ℝ => z*R) he]

theorem one_end_stop {n R S X J b : ℝ} (hb : 0 ≤ b) (hs : S ≤ n*R)
    (h : psi 1 0 R ≤ X+2*coeff 1*(S-R))
    (bal : X = 4*S-8*b-2*J) :
    2*J ≤ ((18*n-1)/4)^2/4-17/32 := by
  unfold psi coeff at h
  linarith only [h,hb,hs,bal,sq_nonneg (R-(18*n-1)/8)]

theorem both_ends_stop {n R S X J b W : ℝ} (hs : S ≤ n*R)
    (h : 2*psi 1 0 R ≤ X+2*coeff 1*(S-R)+W)
    (bal : X = 4*S-8*b-2*J) :
    2*J + 8*b-W ≤ (9*n/2)^2/8-17/16 := by
  unfold psi coeff at h
  linarith only [h,hs,bal,sq_nonneg (R-9*n/8)]

theorem cutoffs {J D n : ℝ} (h : 2*J ≤ ((18*n-1)/4)^2/4-17/32)
    (g : D ≤ (9*n/2)^2/8-17/16) :
    (n = 5 → J < 64 ∧ D < 63) ∧ (n = 4 → J < 40 ∧ D < 40) ∧
    (n = 3 → J < 23 ∧ D < 22) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    subst n <;> constructor <;> linarith only [h,g]

#print axioms params
#print axioms right
#print axioms high_level
#print axioms low_level
#print axioms clipped
#print axioms from_zero
#print axioms two
#print axioms exclude_large
#print axioms expense
#print axioms pitch
#print axioms prior
#print axioms central
#print axioms five_params
#print axioms five_right
#print axioms five_wall
#print axioms accumulate
#print axioms five_speeds
#print axioms one_end_stop
#print axioms both_ends_stop
#print axioms cutoffs
end FiveQuestions.TwoPassages

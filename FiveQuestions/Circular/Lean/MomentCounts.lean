module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Local obstructions, a weighted count, and global excess estimates
for the fixed dilation 1/2. -/
public noncomputable section
open Set Topology Filter MeasureTheory
namespace FiveQuestions.MomentCounts

variable {u w g : ℝ → ℝ} {s : Set ℝ} {b x : ℝ}

/-- The support system with the extra constraint f = u. -/
structure EqualForce (s : Set ℝ) (u w g : ℝ → ℝ) (b : ℝ) : Prop where
  hd : IsOpen s
  hu : ∀ x ∈ s, HasDerivAt u (w x) x
  hw : ∀ x ∈ s, HasDerivAt w (u x*(1-u x^2)/2) x
  hg : ∀ x ∈ s, HasDerivAt g (1-u x^2) x
  he : ∀ x ∈ s, w x = u x * g x - 2*b

theorem first (h : EqualForce s u w g b) (hx : x ∈ s) :
    w x * g x = -(u x*(1-u x^2)/2) := by
  have hd := ((h.hu x hx).mul (h.hg x hx)).sub_const (2*b)
  have he : w =ᶠ[𝓝 x] (fun t => u t * g t - 2*b) :=
    Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ s from h.hd.mem_nhds hx) (fun y hy => h.he y hy)
  have hh := (h.hw x hx).unique (hd.congr_of_eventuallyEq he)
  linarith only [hh]

theorem second (h : EqualForce s u w g b) (hx : x ∈ s) :
    u x*(1-u x^2)*g x = (5*u x^2-3)*w x := by
  have hu := h.hu x hx
  have hd := (h.hw x hx).mul (h.hg x hx)
  have hc := ((hu.mul ((hu.pow 2).const_sub 1)).div_const 2).neg
  have he : (w*g) =ᶠ[𝓝 x] (fun y => -(u y*(1-u y^2)/2)) :=
    Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ s from h.hd.mem_nhds hx) (fun _ hy => first h hy)
  have hh := hd.unique (hc.congr_of_eventuallyEq he)
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hh
  linarith only [hh]

theorem third (h : EqualForce s u w g b) (hx : x ∈ s) :
    u x*(1-u x^2) * (g x^2 - (3-5*u x^2)/2) = 0 := by
  linarith only [congrArg (fun y => y*g x) (second h hx),
    congrArg (fun y => (5*u x^2-3)*y) (first h hx)]

theorem fourth (h : EqualForce s u w g b) (hx : x ∈ s)
    (hn : u x*(1-u x^2) ≠ 0) :
    g x^2 = (3-5*u x^2)/2 :=
  sub_eq_zero.mp ((mul_eq_zero.mp (third h hx)).resolve_left hn)

/-- In particular the force and curvature cannot agree on an open
interval around a point of half-unit curvature. -/
theorem cannot_match (h : EqualForce s u w g b) (hx : x ∈ s)
    (hn : u x*(1-u x^2) ≠ 0) : u x^2 = 2/5 := by
  have hu := h.hu x hx
  have hc : ContinuousAt (fun y => u y*(1-u y^2)) x :=
    hu.continuousAt.mul (continuousAt_const.sub (hu.continuousAt.pow 2))
  have hr : ∀ᶠ y in 𝓝 x, u y*(1-u y^2) ≠ 0 := hc.eventually_ne hn
  have he : (g^2) =ᶠ[𝓝 x] (fun y => (3-5*u y^2)/2) := by
    filter_upwards [h.hd.mem_nhds hx,hr] with y hy hn'
    exact fourth h hy hn'
  have hd := ((((hu.pow 2).const_mul 5).const_sub 3).div_const 2)
  have hh := ((h.hg x hx).pow 2).unique (hd.congr_of_eventuallyEq he)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hh
  have hz : 1-u x^2 ≠ 0 := right_ne_zero_of_mul hn
  apply (mul_left_cancel₀ hz)
  linarith only [congrArg (fun y => y*g x) hh,first h hx,
    congrArg (fun y => y*u x) (first h hx),
    congrArg (fun y => (1-u x^2)*y) (fourth h hx hn)]

theorem half_unit (h : EqualForce s u w g b) (hx : x ∈ s)
    (hc : |u x| = 1/2) : False := by
  have hi : u x ^ 2 = 1/4 := by rw [← sq_abs, hc]; norm_num
  have hn : u x*(1-u x^2) ≠ 0 := mul_ne_zero
    (fun he => by rw [he] at hi; norm_num at hi)
    (by rw [hi]; norm_num)
  linarith only [cannot_match h hx hn,hi]

/-- The scaled force would have zero derivative at a simple oscillator zero. -/
theorem fast {u f g : ℝ → ℝ} {v : ℝ} (hu : HasDerivAt u v x)
    (hf : HasDerivAt f (u x*g x) x) (hz : u x = 0) (hn : v ≠ 0) :
    ¬ u =ᶠ[𝓝 x] f := by
  intro h
  have he := hu.unique (hf.congr_of_eventuallyEq h)
  exact hn (by simpa [hz] using he)

theorem full_moment {P E L H : ℝ} (hl : 0 < L)
    (hp : P^2 = L*E) (hh : H = E-2*L+E) :
    (P^2-L^2)/L = H/2 := by
  apply (div_eq_iff hl.ne').mpr
  rw [hp,hh]
  ring

/-- Convert the quadratic cost into a bound on the linear defect. -/
theorem zero_count {P L C Z : ℝ} (hl : 0 < L) (hc : 0 ≤ C) (hp : L ≤ P)
    (h₁ : Z*L ≤ C*(P^2-L^2)) (h₂ : Z ≤ C*(P+L)) :
    Z ≤ 3*C*(P-L) := by
  have hw : 0 ≤ C*(P-L) := mul_nonneg hc (sub_nonneg.mpr hp)
  rcases le_total P (2*L) with h|h
  · apply le_of_mul_le_mul_right _ hl
    linarith only [h₁,mul_le_mul_of_nonneg_right h hw]
  · linarith only [h₂,mul_le_mul_of_nonneg_left h hc]

theorem reverse_turn {N B P L A T C : ℝ} (hb : B = N+2*T)
    (hP : B ≤ P) (ha : |L-B| ≤ A)
    (hd : A ≤ C*(P-L)) :
    T ≤ (P-N)/2 ∧ P-N ≤ (C+1)*(P-L)+2*T := by
  constructor <;> linarith only [hb,hP,(abs_le.mp ha).2,hd]

theorem weighted_cap {ι : Type*} (S : Finset ι) (D : ι → ℝ)
    {P L C K : ℝ} (hp : L ≤ P) (hl : 0 < L) (hc : 0 ≤ C)
    (hb : ∀ i ∈ S, D i ≤ K)
    (he : P^2-L^2 ≤ L*C*∑ i ∈ S, D i) :
    P-L ≤ C*S.card*K := by
  have h := Finset.sum_le_sum hb
  rw [Finset.sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hl
  linarith only [he,mul_le_mul_of_nonneg_left h (mul_nonneg hl.le hc),
    mul_nonneg (hl.le.trans hp) (sub_nonneg.mpr hp)]

theorem interface_count {r n u v : ℕ}
    (h : 2*r+u+3*v ≤ n) (ho : u = v) :
    2*(r+u+v) ≤ n := by omega

theorem slow_rotation {r n u v : ℕ} (h : 2*r+3*u+3*v ≤ n) :
    2*(r+u+v)+(u+v) ≤ n := by omega

theorem two_ends {r n u v : ℕ} (h : 2*r+3*u+3*v ≤ n)
    (hv : u = v) (hn : n ≤ 4) : u+v = 0 := by omega

theorem tail_error {c e L M T d : ℝ}
    (hl : 0 ≤ L)
    (h : L+M ≤ c*(e+d*L+T)) (hd : c*d ≤ 1/2) :
    L/2+M ≤ c*(e+T) := by
  linarith only [h,mul_le_mul_of_nonneg_right hd hl]

theorem uniform_alignment {a b u v ε t : ℝ}
    (ha : |a-u| ≤ ε) (hb : |b-v| ≤ ε) (ht : t ∈ Icc (0:ℝ) 1) :
    |((1-t)*a+t*b)-((1-t)*u+t*v)| ≤ ε := by
  have h := sub_nonneg.mpr ht.2
  apply abs_le.mpr
  constructor <;> linarith only [
    mul_le_mul_of_nonneg_left (abs_le.mp ha).1 h,
    mul_le_mul_of_nonneg_left (abs_le.mp ha).2 h,
    mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht.1,
    mul_le_mul_of_nonneg_left (abs_le.mp hb).2 ht.1]

#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms cannot_match
#print axioms half_unit
#print axioms fast
#print axioms full_moment
#print axioms zero_count
#print axioms reverse_turn
#print axioms weighted_cap
#print axioms interface_count
#print axioms slow_rotation
#print axioms two_ends
#print axioms tail_error
#print axioms uniform_alignment
end FiveQuestions.MomentCounts

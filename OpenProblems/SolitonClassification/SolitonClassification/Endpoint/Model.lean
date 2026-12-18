import SolitonClassification.Endpoint.Residuals

/-! # The comparison fields and their inhomogeneous equations -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

/-- The turn is ω₀π. The lower and upper limits on a correspond to
15/8 ≤ ω₀² ≤ 12/5. -/
structure Band (a ω₀ : ℝ) : Prop where
  lo : -(1/5) ≤ a
  hi : a ≤ 1/2
  pos : 0 < ω₀
  eq : ω₀^2=1+X a
  side : 9/10 ≤ |sin (ω₀*π)|

def d (a : ℝ) := X a/(1+X a)
def R (a : ℝ) := √(D a/d a)
def slope (a ω₀ : ℝ) := j a/(ω₀*d a*R a)

def K (a t : ℝ) := R a*t*y a t
def E (a ω₀ t : ℝ) := R a^2/2*t^2+a*ω₀^2/D a*(p*t^5-q a*t^6)
def J₁ (a ω₀ t : ℝ) := R a^2+a*ω₀^2/D a*(5*p*t^3-6*q a*t^4)
def I₁ (a ω₀ t : ℝ) := a*ω₀^2/D a*(15*p*t-24*q a*t^2)
def V (a ω₀ t x : ℝ) := J₁ a ω₀ t*x/(2*ω₀)
def F (a t : ℝ) := t*P a t/(d a*R a)
def J₂ (a t : ℝ) := 3*B a*t+2*a*j a-5*a*n*X a*t^3
def I₂ (a t : ℝ) := 3*B a-15*a*n*X a*t^2
def G (a ω₀ t x : ℝ) := J₂ a t*x/(2*ω₀*d a*R a)

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Band
variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem rect (l : 0 ≤ t) (u : t ≤ 1) : Box a t := ⟨b.lo,b.hi,l,u⟩
theorem base : Box a 0 := b.rect le_rfl zero_le_one
theorem ω₀_range : 4/3 ≤ ω₀ ∧ ω₀ ≤ 1.55 := by
  have i := b.base.X_range
  constructor <;> nlinarith [b.pos,b.eq]
theorem turn : ω₀*π < 5 := by
  linarith [mul_le_mul b.ω₀_range.2 (show π ≤ 3.15 by linarith [pi_lt_d2])
    pi_pos.le (by norm_num)]
theorem cos_edge : cos (ω₀*π/2) ≤ -(1/2) := by
  have i : 0 ≤ π-π/3 := by linarith [pi_pos]
  have j : π-π/3 ≤ ω₀*π/2 := by linarith [mul_le_mul_of_nonneg_right b.ω₀_range.1 pi_pos.le]
  have h : ω₀*π/2 ≤ π := by linarith [mul_le_mul_of_nonneg_right b.ω₀_range.2 pi_pos.le,pi_pos]
  have e := cos_le_cos_of_nonneg_of_le_pi i h j
  rwa [cos_pi_sub,cos_pi_div_three] at e

theorem d_range : 7/15 ≤ d a ∧ d a ≤ 7/12 := by
  have q : 0 < 1+X a := by linarith [b.base.xp]
  rw [d,le_div_iff₀ q,div_le_iff₀ q]
  constructor <;> linarith [b.base.X_range]
theorem dp : 0 < d a := by linarith [b.d_range]
theorem DX : d a*ω₀^2=X a := by
  have l := b.base.xp
  rw [b.eq,d,div_mul_cancel₀ _ (by positivity)]
theorem Req : R a^2=D a/d a := Real.sq_sqrt (div_pos b.base.dp b.dp).le
theorem rp : 0 < R a := Real.sqrt_pos.mpr (div_pos b.base.dp b.dp)

theorem Rlim : R a ≤ 2 := by
  have l : D a ≤ 1.865 := by nlinarith [b.base.D2,b.base.H_range]
  have j : R a^2 ≤ 4 := by rw [b.Req,div_le_iff₀ b.dp];linarith [b.d_range]
  nlinarith [b.rp]
theorem edge : 1/2 < slope a ω₀ := by
  rw [slope,lt_div_iff₀ (mul_pos (mul_pos b.pos b.dp) b.rp)]
  linarith [mul_le_mul (mul_le_mul b.ω₀_range.2 b.d_range.2 b.dp.le (by norm_num))
    b.Rlim b.rp.le (by norm_num),b.base.j_range]

end Band

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Band
variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem lowerD (p : a ≤ 0) : 1.82 ≤ D a := by
  have i : 5/3 ≤ H a := by unfold H B c;nlinarith
  nlinarith [b.base.D2,b.base.dp]

theorem lowerR (h : Box a t) : 3 ≤ R a^2*y a t^2 := by
  rw [b.Req,div_mul_eq_mul_div,le_div_iff₀ b.dp]
  rcases le_total a 0 with l|l
  · linarith [mul_le_mul (b.lowerD l) (show 0.975 ≤ y a t^2 from h.root_range.1.trans_eq h.y2.symm)
      (by norm_num) h.dp.le,b.d_range]
  have i : d a ≤ 5/9 := by
    have j : 0 < 1+X a := by linarith [h.xp]
    rw [d,div_le_iff₀ j]
    unfold X
    linarith
  have j : 1 ≤ y a t^2 := by rw [h.y2];linarith [mul_nonneg l h.U_range.1]
  linarith [le_mul_of_one_le_right h.dp.le j,h.D_range]
theorem K2 (h : Box a t) : 3*t^2 ≤ K a t^2 ∧ K a t^2 ≤ 13/3*t^2 := by
  have q : R a^2*y a t^2 ≤ 13/3 := by
    linarith [mul_le_mul (pow_le_pow_left₀ b.rp.le b.Rlim 2)
      (show y a t^2 ≤ 1.0625 by rw [h.y2];exact h.root_range.2)
      (sq_nonneg _) (by norm_num)]
  rw [K,mul_pow,mul_pow]
  constructor <;> linarith [mul_le_mul_of_nonneg_right q (sq_nonneg t),
    mul_le_mul_of_nonneg_right (b.lowerR h) (sq_nonneg t)]
theorem Kp (h : Box a t) (l : 0 < t) : 0 < K a t :=
  mul_pos (mul_pos b.rp l) h.yp
theorem Eeq (h : Box a t) : E a ω₀ t=K a t^2/2 := by
  rw [E,K,mul_pow,mul_pow,b.Req,h.y2,U,W]
  have w := h.dp
  have i := b.dp
  rw [←b.DX,show H a=D a^2/2 by linarith [h.D2]]
  field_simp

theorem Feq (h : Box a t) : F a t=K a t*rho a t := by
  have w := h.dp
  have i := b.dp
  have l := h.yp
  have v := b.rp
  have j := (eq_div_iff i.ne').mp b.Req
  unfold F K rho
  field_simp
  linear_combination -(t*P a t)*j

end Band

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Band
variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem zeroLaw : d a*R a^2=D a := by
  rw [b.Req,mul_div_cancel₀ _ b.dp.ne']

theorem sourceV (t : ℝ) :
    I₁ a ω₀ t*(1-t^4)/(4*ω₀^2)-J₁ a ω₀ t*t^2/(2*ω₀^2) =
      source a t-E a ω₀ t := by
  have d0 := b.dp
  have w := b.pos
  have u := b.base.dp
  unfold source E J₁ I₁ b₁
  rw [b.Req,show H a=D a^2/2 by linarith [b.base.D2],←b.DX]
  field_simp
  have l : ω₀^2-1=d a*ω₀^2 := by rw [b.DX];linarith [b.eq]
  linear_combination (4*D a^2*t^2+8*a*ω₀^2*d a*(p*t^5-q a*t^6))*l

theorem sourceG (_h : Box a t) :
    K a t*(I₂ a t*(1-t^4)-2*J₂ a t*t^3)+4*ω₀^2*t*d a*R a*K a t*F a t =
      4*ω₀^2*t*d a*R a*(1+r₂ a t) := by
  have u := b.dp
  have l := b.rp
  have w := b.pos
  unfold I₂ J₂ K F r₂ P L g
  field_simp
  have i : ω₀^2=1+X a := b.eq
  have e' : d a=X a/ω₀^2 := (eq_div_iff (pow_ne_zero 2 w.ne')).mpr b.DX
  rw [e']
  field_simp
  ring_nf
  all_goals rw [i]
  all_goals unfold X B
  all_goals ring

end Band

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.Band.turn
#print axioms ClosedSimilarity.Endpoint.Band.cos_edge
#print axioms ClosedSimilarity.Endpoint.Band.edge
#print axioms ClosedSimilarity.Endpoint.Band.K2
#print axioms ClosedSimilarity.Endpoint.Band.Eeq
#print axioms ClosedSimilarity.Endpoint.Band.Feq
#print axioms ClosedSimilarity.Endpoint.Band.sourceV
#print axioms ClosedSimilarity.Endpoint.Band.sourceG

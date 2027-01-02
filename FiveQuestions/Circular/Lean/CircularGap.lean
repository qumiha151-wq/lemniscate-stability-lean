module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Energy identities and a localized estimate for the large-state region. -/
public noncomputable section
open MeasureTheory
namespace FiveQuestions.CircularGap

theorem excess {L I A D : ℝ} (h : D = I - 2*A + L) :
    L*I - A^2 = L*D - (L-A)^2 := by
  rw [h]
  ring

theorem expansion {L I A D h : ℝ} (ht : D = I - 2*A + L)
    (ha : A = L+h) :
    L*I = A^2 + D*A - h*(h+D) := by
  rw [ht,ha]
  ring

theorem limit_error {P L A D h : ℝ} (ht : P^2-A^2=L*D-h^2)
    (ha : A = L+h) (hd : 0 ≤ D) :
    |2*A*(P-A)-A*D| ≤ |h| * D+h^2+(P-A)^2 := by
  have he : 2*A*(P-A)-A*D = -(h*D) - h^2 - (P-A)^2 := by
    rw [ha] at ht ⊢
    linarith only [ht]
  rw [he]
  rw [abs_le]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self h) hd,
    mul_le_mul_of_nonneg_right (neg_le_abs h) hd,sq_nonneg h,sq_nonneg (P-A)]

theorem tangent (u : ℝ) (hu : -2 ≤ u) :
    1 + 3*(u-1) ≤ u^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (u-1)) (show 0 ≤ u+2 by linarith)]

theorem rescale {P L r x : ℝ} (hp : 0 ≤ P) (h : 0 ≤ x) (hx : x ≤ 1)
    (hl : L = x * P) (hr : r = x^2) : 0 ≤ P-L ∧ P-L ≤ (1-r)*P := by
  rw [hl,hr]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hx hp]
  · nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx h) hp]

theorem absorb {J R a c B X : ℝ} (ha : 0 ≤ a) (hr : 0 < R)
    (hR : 2*a*c ≤ R) (hX : 0 ≤ X)
    (hj : J ≤ B + c*X/R) (hx : X ≤ a*(B+J)) : X ≤ 4*a*B := by
  have h1 : a * (c*X/R) ≤ X/2 := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hR hX]
  linarith only [h1,hx,mul_le_mul_of_nonneg_left hj ha]

def trunc (K x : ℝ) := max 0 (x^3-K^3)

/-- In the second case of the window alternative, the local mass pays for
the entire negative part of the second difference. -/
theorem window {K a b x δ E : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (hδ : 0 < δ)
    (he : 0 ≤ E) (h : K < x → (2+δ)*x^3 ≤ a^3+b^3 ∨ δ*x^2 ≤ E) :
    (if K < x then δ*x^3 else 0) ≤ trunc K a + trunc K b - 2*trunc K x +
      (if K < x then (2+δ)/δ*x*E else 0) := by
  unfold trunc
  have ha := le_max_left (0:ℝ) (a^3-K^3)
  have hb := le_max_left (0:ℝ) (b^3-K^3)
  by_cases hlt : K < x
  · rw [if_pos hlt, if_pos hlt, max_eq_right
      (sub_nonneg.mpr (pow_le_pow_left₀ hK hlt.le 3))]
    rcases h hlt with h1|h1
    · linarith only [h1,le_max_right 0 (a^3-K^3),le_max_right 0 (b^3-K^3),
        show 0 ≤ (2+δ)/δ*x*E by positivity, show 0 ≤ K^3 by positivity]
    · have hd := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ (2+δ)/δ*x by positivity)
      have h2 : (2+δ)/δ*x*(δ*x^2) = (2+δ)*x^3 := by field_simp
      rw [h2] at hd
      linarith only [hd,ha,hb,show 0 ≤ K^3 by positivity]
  · rw [if_neg hlt,if_neg hlt, max_eq_left
      (sub_nonpos.mpr (pow_le_pow_left₀ hx (le_of_not_gt hlt) 3))]
    linarith

/-- Integration in the time variable dv = ds / D. The two shifts are
inverses in the application, though this cancellation needs only invariance. -/
theorem cancel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S T : α ≃ᵐ α} (hs : MeasurePreserving S μ μ)
    (ht : MeasurePreserving T μ μ) {p q f : α → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ) (hf : Integrable f μ)
    (h : ∀ x, f x ≤ p (S x) + p (T x) - 2*p x + q x) :
    (∫ x, f x ∂μ) ≤ ∫ x, q x ∂μ := by
  have ha : Integrable (fun x => p (S x)) μ := hs.integrable_comp_of_integrable hp
  have hb : Integrable (fun x => p (T x)) μ := ht.integrable_comp_of_integrable hp
  have hc : Integrable (fun x => p (S x) + p (T x)) μ := ha.add hb
  have hd : Integrable (fun x => p (S x) + p (T x) - 2*p x) μ :=
    hc.sub (hp.const_mul 2)
  have hm := integral_mono hf (hd.add hq) h
  simp only [Pi.add_apply] at hm
  rw [integral_add hd hq, integral_sub hc (hp.const_mul 2), integral_add ha hb,
    integral_const_mul,hs.integral_comp' p,ht.integral_comp' p] at hm
  linarith

#print axioms excess
#print axioms expansion
#print axioms limit_error
#print axioms tangent
#print axioms rescale
#print axioms absorb
#print axioms window
#print axioms cancel
end FiveQuestions.CircularGap

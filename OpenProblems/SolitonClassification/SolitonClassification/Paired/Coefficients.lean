import SolitonClassification.Endpoint.Theorem

/-! # The rotation test and its coefficients -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

/-- Coefficients of the auxiliary rotation test. -/
def amp (a ω₀ : ℝ) := R a^2/(2*ω₀)
def mass (a ω₀ : ℝ) := amp a ω₀/ω₀
def mix (a ω₀ : ℝ) := d a*amp a ω₀
def tail (a ω₀ t : ℝ) := a*ω₀*(5*p-6*q a*t)/(2*D a*R a*y a t)
def adj (a ω₀ t : ℝ) := tail a ω₀ t*t^2

/-- The squared errors are coupled through the comparison ratio. -/
def form (r v n y : ℝ) := n^2-r*n*y+(1+v)*y^2/2

def tax (a ω₀ t : ℝ) := adj a ω₀ t*(1+r₂ a t/2)+mix a ω₀*F a t

theorem splitV {a ω₀ t : ℝ} (b : Band a ω₀) (h : Box a t) (u : ℝ) :
    V a ω₀ t u = amp a ω₀*u+K a t*adj a ω₀ t*u := by
  have l := b.pos
  have m := b.rp
  have j := h.dp
  have e := h.yp
  unfold V J₁ amp K adj tail
  field_simp

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem mass_eq : mass a ω₀=D a/(2*X a) := by
  unfold mass amp
  rw [b.Req,←b.DX]
  have d0 := b.dp
  have pos := b.pos
  field_simp

theorem mass_pos : 0.63 ≤ mass a ω₀ := by
  rw [mass_eq b,le_div_iff₀ (mul_pos two_pos b.base.xp)]
  linarith [b.base.D_range,b.base.X_range]

theorem mix_eq : mix a ω₀ = D a/(2*ω₀) := by
  unfold mix amp
  rw [←mul_div_assoc,b.zeroLaw]

theorem mix_pos : 0 < mix a ω₀ := by
  rw [mix_eq b]
  exact div_pos b.base.dp (mul_pos two_pos b.pos)

theorem mix_sq : mix a ω₀^2 = mass a ω₀*(D a/2)*d a := by
  rw [mix_eq b,mass_eq b,←b.DX]
  have w := b.pos
  have m := b.dp
  field_simp

theorem ratio_sq : mix a ω₀^2*R a^2=mass a ω₀*H a := by
  rw [mix_sq b,mul_assoc _ (d a),b.zeroLaw,mul_assoc]
  congr 1
  linarith [b.base.D2]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

variable {a t : ℝ} (h : Box a t)
include h

theorem denom : 1.73 ≤ D a*y a t := by
  linarith [mul_le_mul h.D_range.1 h.y_range.1 (by norm_num) h.dp.le]

theorem rho_lower : -(0.12*t) ≤ rho a t := by
  have i := mul_pos h.dp h.yp
  rw [rho,le_div_iff₀ i,P]
  have n : 0 ≤ L a t := by linarith [h.L_range,h.zero]
  have p : 0 ≤ B a := by unfold B; linarith [h.hi]
  linarith only [mul_le_mul_of_nonneg_right h.lo n,h.L_range.2,
    mul_nonneg p (sq_nonneg t),mul_le_mul_of_nonneg_right (denom h) h.zero,h.zero]

theorem rho_negative (j : a ≤ 0) : rho a t ≤ t^2 := by
  have e : 0.82*t^2 ≤ L a t := by
    nlinarith [h.zero,h.one,h.L_range.1]
  have q := mul_le_mul_of_nonpos_left e j
  rw [rho,div_le_iff₀ (mul_pos h.dp h.yp),P,B]
  linarith only [q,mul_le_mul_of_nonneg_right h.lo (sq_nonneg t),
    mul_le_mul_of_nonneg_right (denom h) (sq_nonneg t),sq_nonneg t]

theorem rho_positive (j : 0 ≤ a) :
    0 ≤ rho a t ∧ rho a t ≤ 0.68*t^2+0.29*t := by
  have i := mul_pos h.dp h.yp
  have n : 0 ≤ L a t := by linarith [h.L_range,h.zero]
  have p : 0 ≤ B a := by unfold B; linarith [h.hi]
  refine ⟨div_nonneg (add_nonneg (mul_nonneg p (sq_nonneg t)) (mul_nonneg j n)) i.le,?_⟩
  have q : 0 ≤ t-t^2 := by nlinarith [h.zero,h.one]
  rw [rho,div_le_iff₀ i,P,B]
  linarith only [mul_le_mul_of_nonneg_left h.L_range.2 j,mul_le_mul_of_nonneg_right h.hi q,
    mul_le_mul_of_nonneg_right (denom h) h.zero,
    mul_le_mul_of_nonneg_right (denom h) (sq_nonneg t),sq_nonneg t,h.zero]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

variable {a t : ℝ} (h : Box a t)
include h

theorem rho_shape : rho a t ^2 ≤ 0.25*t^2+0.75*(t^2)^2 := by
  rcases le_total a 0 with j|j
  · rcases le_total (rho a t) 0 with u|u
    · have i := pow_le_pow_left₀ (neg_nonneg.mpr u) (neg_le.mp (rho_lower h)) 2
      linarith only [i,sq_nonneg t,sq_nonneg (t^2)]
    have i := pow_le_pow_left₀ u (rho_negative h j) 2
    have k : t^2 ≤ 1 := by nlinarith [h.zero,h.one]
    linarith only [i,mul_le_of_le_one_right (sq_nonneg t) k]
  obtain ⟨u,v⟩ := rho_positive h j
  linarith only [pow_le_pow_left₀ u v 2,sq_nonneg (0.5*t^2-0.3944*t),sq_nonneg t,sq_nonneg (t^2)]

theorem carrier : 0 ≤ 5*p-6*q a*t ∧ 5*p-6*q a*t ≤ 1.15 := by
  have i : 0 ≤ q a := by linarith [h.q_range]
  unfold p
  constructor <;> linarith [mul_le_of_le_one_right i h.one,h.q_range,mul_nonneg i h.zero]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem gain (h : Box a t) : 0 ≤ ω₀*(5*p-6*q a*t)/(2*D a*R a*y a t) ∧
    ω₀*(5*p-6*q a*t)/(2*D a*R a*y a t) ≤ 0.3 := by
  have v : 1.73 ≤ R a*y a t := by
    nlinarith [b.lowerR h,mul_pos b.rp h.yp]
  have d0 : 0 < 2*D a*R a*y a t := mul_pos (mul_pos (mul_pos two_pos h.dp) b.rp) h.yp
  refine ⟨div_nonneg (mul_nonneg b.pos.le (carrier h).1) d0.le,?_⟩
  rw [div_le_iff₀ d0]
  linarith only [mul_le_mul b.ω₀_range.2 (carrier h).2 (carrier h).1 (by norm_num),
    mul_le_mul h.D_range.1 v (by norm_num) h.dp.le]

theorem tail_bounds (h : Box a t) : -0.06 ≤ tail a ω₀ t ∧ tail a ω₀ t ≤ 0.15 ∧
    -0.06*t^2 ≤ rho a t*tail a ω₀ t := by
  let c := ω₀*(5*p-6*q a*t)/(2*D a*R a*y a t)
  have w : 0 ≤ c ∧ c ≤ 0.3 := gain b h
  have e : tail a ω₀ t=a*c := by unfold tail c;ring
  rw [e]
  have i : -0.06 ≤ a*c := by linarith [mul_le_mul_of_nonneg_right b.lo w.1]
  refine ⟨i,by linarith [mul_le_mul_of_nonneg_right b.hi w.1],?_⟩
  rcases le_total a 0 with j|j
  · have g := mul_le_mul_of_nonpos_right (rho_negative h j)
      (mul_nonpos_of_nonpos_of_nonneg j w.1)
    linarith [mul_le_mul_of_nonneg_left i (sq_nonneg t)]
  linarith [mul_nonneg (rho_positive h j).1 (mul_nonneg j w.1),sq_nonneg t]

theorem adj_bounds (h : Box a t) : adj a ω₀ t ^2 ≤ 0.0225*(t^2)^2 ∧
    -0.06*(t^2)^2 ≤ rho a t*adj a ω₀ t := by
  obtain ⟨i,j,v⟩ := tail_bounds b h
  have r : tail a ω₀ t^2 ≤ 0.0225 := by nlinarith
  rw [adj,mul_pow]
  exact ⟨mul_le_mul_of_nonneg_right r (sq_nonneg _),
    by linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg t)]⟩

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.splitV
#print axioms ClosedSimilarity.Paired.mass_pos
#print axioms ClosedSimilarity.Paired.mix_sq
#print axioms ClosedSimilarity.Paired.ratio_sq
#print axioms ClosedSimilarity.Paired.rho_negative
#print axioms ClosedSimilarity.Paired.rho_positive
#print axioms ClosedSimilarity.Paired.rho_shape
#print axioms ClosedSimilarity.Paired.tail_bounds
#print axioms ClosedSimilarity.Paired.adj_bounds

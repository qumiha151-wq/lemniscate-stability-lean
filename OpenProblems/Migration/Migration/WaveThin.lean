import Migration.WaveExplicit

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Base

/-- Major semiaxis one and minor semiaxis δ. -/
def thin {δ : ℝ} (h : 0 < δ) : Base :=
  from_axes 1 ⟨0,δ⟩ (by simpa [area] using h)

structure Aligned (p : Base) : Prop where
  top : p.δ ≤ 1
  lower : ∀ x, p.δ ≤ ‖p.G x‖
  upper : ∀ x, ‖p.G x‖ ≤ 1
  small : ∀ x, |(p.G x).im| ≤ p.δ

theorem minor {δ : ℝ} (h : 0 < δ) : (thin h).δ = δ := by
  simp [thin,from_axes,area]

theorem thin_aligned {δ : ℝ} (h : 0 < δ) (le : δ ≤ 1) : Aligned (thin h) := by
  have g (x : ℝ) : ((thin h).G x).re = -Real.sin x ∧ ((thin h).G x).im = Real.cos x * δ := by
    simp only [thin,from_axes,speed,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,Complex.one_re,Complex.one_im,mul_one,mul_zero,add_zero,zero_add,and_self]
  have n (x : ℝ) : ‖(thin h).G x‖^2 = Real.sin x ^ 2 + Real.cos x ^ 2 * δ^2 := by
    rw [← sq,scal,(g x).1,(g x).2]
    ring
  have w : δ^2 ≤ 1 := by nlinarith
  refine ⟨(minor h).trans_le le,?_,?_,?_⟩
  · intro x
    rw [minor h]
    nlinarith only [n x,norm_nonneg ((thin h).G x),h,
      mul_le_mul_of_nonneg_left w (sq_nonneg (Real.sin x)),
      congrArg (· * δ^2) (Real.sin_sq_add_cos_sq x)]
  · intro x
    nlinarith only [n x,Real.sin_sq_add_cos_sq x,
      mul_le_mul_of_nonneg_left w (sq_nonneg (Real.cos x))]
  · intro x
    rw [(g x).2,abs_mul,abs_of_pos h,minor h]
    exact mul_le_of_le_one_left h.le (Real.abs_cos_le_one x)

variable {p : Base} (a : p.Aligned)
theorem bound_cosine (p : Base) (x : ℝ) : |p.cosine x| ≤ 1 := by
  have h := p.unit x
  nlinarith [sq_abs (p.cosine x),sq_nonneg (p.sine x)]

include a in
theorem bound_sine (x : ℝ) : |p.sine x| * ‖p.G x‖ ≤ 2*p.δ := by
  have g := norm_pos_iff.mpr (p.regular x)
  unfold sine
  rw [abs_div,abs_of_pos (p.positive x),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [M,sq,div_mul_eq_mul_div,div_le_iff₀ (pow_pos g _)]
  have b := mul_le_mul (Complex.abs_re_le_norm (p.G x)) (a.small x)
    (abs_nonneg _) g.le
  linarith only [mul_le_mul_of_nonneg_right b g.le]
end Base

namespace Inverse
variable {p : Base} {v : ℝ → ℂ} {K : ℝ}
def Size (p : Base) (v : ℝ → ℂ) (K : ℝ) : Prop :=
  ∀ z, |(v z).re| + p.δ * |(v z).im| ≤ p.δ * K

theorem pointwise (a : p.Aligned) (h : Size p v K) (x : ℝ) :
    |tangent p v x| ≤ p.δ * K ∧ |mx p v x| ≤ p.δ * K ∧ |my p v x| ≤ K := by
  have l := (Complex.abs_re_le_norm (p.G x)).trans (a.upper x)
  have k := mul_le_of_le_one_left (abs_nonneg (v x).re) l
  have z := mul_le_mul_of_nonneg_right (a.small x) (abs_nonneg (v x).im)
  have t : |(p.G x).re*(v x).re| + |(p.G x).im*(v x).im| ≤ p.δ * K := by
    rw [abs_mul,abs_mul]
    exact (add_le_add k z).trans (h x)
  refine ⟨(abs_add_le _ _).trans t,?_,?_⟩
  · rw [mx,Complex.mul_re]
    exact (abs_sub _ _).trans t
  · rw [my,Complex.mul_im]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have b := (Complex.abs_im_le_norm (p.G x)).trans (a.upper x)
    apply le_trans (add_le_add (mul_le_of_le_one_left (abs_nonneg _) l)
      (mul_le_of_le_one_left (abs_nonneg _) b))
    apply (mul_le_mul_iff_right₀ p.pos).mp
    linarith only [h x,mul_le_of_le_one_left (abs_nonneg (v x).re) a.top]

end Inverse

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Base.thin_aligned
#print axioms MigrationGeometry.Wave.Plane.Inverse.pointwise

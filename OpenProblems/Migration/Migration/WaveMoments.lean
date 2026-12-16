import Migration.WaveInverse

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Inverse
variable (p : Base) (v : ℝ → ℂ)
def mx (z : ℝ) := (p.G z * v z).re
def my (z : ℝ) := (p.G z * v z).im

/-- Just the pairings of v with the tangent acted on by three
    constant symmetric matrices. -/
def moments : Prop := int (tangent p v) T = 0 ∧ int (mx p v) T = 0 ∧ int (my p v) T = 0

theorem rotate_x (z : ℝ) :
    p.cosine z * tangent p v z - p.sine z * normal p v z = mx p v z := by
  have h := (p.positive z).ne'
  unfold Base.cosine Base.sine tangent normal mx
  field_simp
  rw [Complex.mul_re]
  unfold Base.M scal area
  ring

theorem rotate_y (z : ℝ) :
    p.sine z * tangent p v z + p.cosine z * normal p v z = my p v z := by
  have h := (p.positive z).ne'
  unfold Base.cosine Base.sine tangent normal my
  field_simp
  rw [Complex.mul_im]
  unfold Base.M scal area
  ring

variable {v}
theorem integrate_diff {f h d : ℝ → ℝ} {r : ℝ} (ch : Continuous h) (cd : Continuous d)
    (e : ∀ x, HasDerivAt f (r*h x+d x) x) (z : ℝ) :
    f z = f 0 + r * int h z + int d z := by
  have a (x : ℝ) : HasDerivAt (fun y => f y - r * int h y - int d y) 0 x := by
    convert ((e x).sub ((apply_int ch x).const_mul r)).sub (apply_int cd x) using 1 <;> try rfl
    ring
  have w := fixed a z
  rw [start,start] at w
  linarith

theorem real_primitive (sm : ContDiff ℝ ∞ v) (x : ℝ) :
    p.cosine x * q p v x = p.cosine 0 * q p v 0 + 2*p.δ * int (j p v) x + int (mx p v) x := by
  apply integrate_diff (d := mx p v) (f := fun z => p.cosine z * q p v z)
    (smooth_j p sm).continuous (Complex.continuous_re.comp (p.smooth.continuous.mul sm.continuous))
  intro z
  convert (p.dc z).mul (dq p sm z) using 1 <;> try rfl
  rw [← rotate_x]
  unfold j y Base.rate
  have a := p.pos.ne'
  have b := (p.positive z).ne'
  field_simp
  ring

theorem imag_primitive (sm : ContDiff ℝ ∞ v) (x : ℝ) :
    p.sine x * q p v x = p.sine 0 * q p v 0 + 2*p.δ * int (k p v) x + int (my p v) x := by
  apply integrate_diff (d := my p v) (f := fun z => p.sine z * q p v z)
    (smooth_k p sm).continuous (Complex.continuous_im.comp (p.smooth.continuous.mul sm.continuous))
  intro z
  convert (p.ds z).mul (dq p sm z) using 1 <;> try rfl
  rw [← rotate_y]
  unfold k y Base.rate
  have a := p.pos.ne'
  have b := (p.positive z).ne'
  field_simp
  ring

theorem moment_criterion (sm : ContDiff ℝ ∞ v) : compatible p v ↔ moments p v := by
  unfold compatible moments
  apply and_congr_right
  intro e
  have q0 : q p v T = q p v 0 := by simp only [q,adjust,e,start]
  have u := real_primitive p sm T
  have w := imag_primitive p sm T
  have c : p.cosine T = p.cosine 0 := by simpa using cp p 0
  have s : p.sine T = p.sine 0 := by simpa using sp p 0
  rw [q0,c] at u
  rw [q0,s] at w
  have d := (mul_pos (show (0:ℝ) < 2 by norm_num) p.pos).ne'
  constructor
  · rintro ⟨a,b⟩
    rw [a] at u
    rw [b] at w
    constructor <;> linarith
  · rintro ⟨a,b⟩
    rw [a] at u
    rw [b] at w
    exact ⟨(mul_eq_zero.mp (show 2*p.δ * int (j p v) T = 0 by linarith)).resolve_left d,
      (mul_eq_zero.mp (show 2*p.δ * int (k p v) T = 0 by linarith)).resolve_left d⟩

end Inverse

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Inverse.moment_criterion

import Migration.WaveUniform
import Migration.WaveTensor

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

structure Axes (p : Base) : Prop extends p.Aligned where
  xr : ∀ x, (p.X x).re = Real.cos x
  xi : ∀ x, (p.X x).im = p.δ * Real.sin x
  gr : ∀ x, (p.G x).re = -Real.sin x
  gi : ∀ x, (p.G x).im = p.δ * Real.cos x

theorem on_thin {δ : ℝ} (h : 0 < δ) (le : δ ≤ 1) : Axes (Base.thin h) := by
  refine ⟨Base.thin_aligned h le,?_,?_,?_,?_⟩ <;> intro x
  all_goals
    simp only [area,Base.thin,Base.from_axes,Base.path,Base.speed,Complex.add_re,
      Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.one_re,
      Complex.one_im]
    ring

variable {p : Base}

theorem sizeX (a : Axes p) (x : ℝ) : ‖p.X x‖ ≤ 1 := by
  have h := a.top
  have v := p.pos
  have t : p.δ^2 ≤ 1 := by nlinarith
  have e := sq (p.X x)
  rw [scal,a.xr,a.xi] at e
  nlinarith only [e,Real.sin_sq_add_cos_sq x,mul_le_mul_of_nonneg_left t
    (sq_nonneg (Real.sin x))]

theorem reflection (f : Response p) (x : ℝ) :
    ‖deriv f.U x‖ = ‖f.W x‖ := by
  rw [(f.dx x).deriv]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sq,← sq]
  have h := f.proj x
  simp only [scal,Base.M,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul] at h ⊢
  linear_combination -f.d x * h

def mixed (f : Response p) (x : ℝ) :=
  - (p.X x * f.U x + p.G x * f.W x).im

theorem cross (f : Response p) (x : ℝ) :
    HasDerivAt (mixed f) (my p f.V x) x := by
  have u := ((p.dx x).mul (f.dx x)).add ((p.dg x).mul (f.dw x))
  convert (im u).neg using 1 <;> try rfl
  simp only [my,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
    Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

def height (p : Base) (v : ℝ → ℂ) := int (q p v) Real.pi
def tilt (p : Base) (v : ℝ → ℂ) := height p v + p.δ * int (my p v) Real.pi

theorem forced (a : Axes p) (f : Response p) (per : Function.Periodic f.U T)
    (sm : ContDiff ℝ ∞ f.V) :
    height p f.V = -p.δ * ((f.U 0).im + (f.U Real.pi).im) ∧
    tilt p f.V = p.δ^2 * ((deriv f.U 0).re + (deriv f.U Real.pi).re) := by
  have w := (f.variation_of_constants per sm).1
  have h := integrate (smooth_q p sm).continuous
    (show ∀ z, HasDerivAt f.P (q p f.V z) z from fun z => by rw [← w]; exact f.dP z) Real.pi
  have m : Continuous (my p f.V) := Complex.continuous_im.comp
    (p.smooth.continuous.mul sm.continuous)
  have c := integrate m (cross f) Real.pi
  rw [(f.dx 0).deriv,(f.dx Real.pi).deriv]
  simp only [Response.P,mixed,scal,Complex.mul_im,Complex.add_im,Complex.sub_re,Complex.smul_re,
    smul_eq_mul,a.xr,a.xi,a.gr,a.gi,Real.cos_zero,Real.cos_pi,Real.sin_zero,Real.sin_pi] at h c ⊢
  unfold tilt height
  constructor
  · linarith only [h]
  · linarith only [h,congrArg (p.δ * ·) c]

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.on_thin
#print axioms MigrationGeometry.Wave.Plane.Tip.reflection
#print axioms MigrationGeometry.Wave.Plane.Tip.forced

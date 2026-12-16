import Migration.WaveFrame

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Base

def path (a b : ℂ) (x : ℝ) := Real.cos x • a + Real.sin x • b
def speed (a b : ℂ) (x : ℝ) := (-Real.sin x) • a + Real.cos x • b

def from_axes (a b : ℂ) (pos : 0 < area a b) : Base where
  X := path a b
  G := speed a b
  δ := area a b
  pos := pos
  wr := by
    intro x
    simp only [area,path,speed,Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,smul_eq_mul]
    linear_combination (a.re*b.im-a.im*b.re)*Real.sin_sq_add_cos_sq x
  dx := by
    intro x
    exact ((Real.hasDerivAt_cos x).smul_const a).add ((Real.hasDerivAt_sin x).smul_const b)
  dg := by
    intro x
    convert (((Real.hasDerivAt_sin x).neg.smul_const a).add
      ((Real.hasDerivAt_cos x).smul_const b)) using 1 <;> try rfl
    unfold path
    module

variable (p : Base)

theorem regular (x : ℝ) : p.G x ≠ 0 := by
  have h := p.positive x
  rw [M,sq] at h
  intro e
  simp [e] at h

def steady : Sheet univ ℂ where
  a := 1
  M := p.M
  X := fun _ => p.X
  G := fun _ => p.G
  V := fun _ _ => 0
  B := fun _ _ => 0
  D := fun _ _ => 1
  mass := p.positive
  regular := fun _ _ => p.regular
  rate := by
    intro t x
    rw [M,sq,div_self (pow_ne_zero _ (norm_pos_iff.mpr (p.regular x)).ne')]
  dx := fun _ _ => p.dx
  dt := fun t _ x => hasDerivAt_const t (p.X x)
  dxt := fun _ _ x => hasDerivAt_const x (0:ℂ)
  dtx := fun t _ x => hasDerivAt_const t (p.G x)
  equation := by
    intro _ _ z
    simp only [one_smul,inv_one,zero_add,neg_smul]
    exact p.dg z

theorem level (t x : ℝ) :
    p.steady.R t x = (‖p.X 0‖ ^ 2 + ‖p.G 0‖ ^ 2) / 2 := by
  have w (y : ℝ) : HasDerivAt (p.steady.R t) 0 y := by
    simpa [Sheet.flux,steady] using p.steady.space (t := t) (mem_univ _) y
  have k := is_const_of_deriv_eq_zero
    (show Differentiable ℝ (p.steady.R t) from fun z => (w z).differentiableAt)
    (fun z => (w z).deriv) x 0
  simpa [Sheet.R,Sheet.W,steady] using k

end Base

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Base.from_axes
#print axioms MigrationGeometry.Wave.Plane.Base.steady
#print axioms MigrationGeometry.Wave.Plane.Base.level

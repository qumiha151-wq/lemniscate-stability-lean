import Migration.WavePlane

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- The linearized first-order system about the stationary ellipse,
    at a single time. U and V vary position and velocity. -/
structure Response (p : Base) where
  U : ℝ → ℂ
  V : ℝ → ℂ
  W : ℝ → ℂ
  d : ℝ → ℝ
  dx : ∀ x, HasDerivAt U (W x - d x • p.G x) x
  dw : ∀ x, HasDerivAt W (-U x - V x + d x • p.X x) x
  proj : ∀ x, 2 * scal (p.G x) (W x) = d x * p.M x

/-- A differentiable one-parameter variation at a time slice,
    specified in first-order variables. Only interchange of the
    two mixed derivatives is needed. The equations need hold
    in an arbitrarily small open interval about zero. -/
structure Variation (p : Base) where
  X : ℝ → ℝ → ℂ
  V : ℝ → ℝ → ℂ
  G : ℝ → ℝ → ℂ
  W : ℝ → ℝ → ℂ
  Z : ℝ → ℝ → ℂ
  D : ℝ → ℝ → ℝ
  x0 : X 0 = p.X
  v0 : ∀ z, V 0 z = 0
  g0 : G 0 = p.G
  w0 : W 0 = p.G
  z0 : ∀ z, Z 0 z = -p.X z
  d0 : ∀ z, D 0 z = 1
  xg : ∀ z, ∀ᶠ h in 𝓝 (0:ℝ), HasDerivAt (X h) (G h z) z
  wz : ∀ z, ∀ᶠ h in 𝓝 (0:ℝ), HasDerivAt (W h) (Z h z) z
  density : ∀ z, ∀ᶠ h in 𝓝 (0:ℝ), D h z * scal (G h z) (G h z) = p.M z
  momentum : ∀ z, ∀ᶠ h in 𝓝 (0:ℝ), W h z = D h z • G h z
  equation : ∀ z, ∀ᶠ h in 𝓝 (0:ℝ), D h z • Z h z = -X h z - V h z
  ux : ℝ → ℂ
  uv : ℝ → ℂ
  ug : ℝ → ℂ
  uw : ℝ → ℂ
  uz : ℝ → ℂ
  ud : ℝ → ℝ
  dx : ∀ z, HasDerivAt (fun h => X h z) (ux z) 0
  dv : ∀ z, HasDerivAt (fun h => V h z) (uv z) 0
  dg : ∀ z, HasDerivAt (fun h => G h z) (ug z) 0
  dw : ∀ z, HasDerivAt (fun h => W h z) (uw z) 0
  dz : ∀ z, HasDerivAt (fun h => Z h z) (uz z) 0
  dd : ∀ z, HasDerivAt (fun h => D h z) (ud z) 0
  crossX : ∀ z, HasDerivAt ux (ug z) z
  crossW : ∀ z, HasDerivAt uw (uz z) z

namespace Variation
variable {p : Base} (f : Variation p) (z : ℝ)

theorem vary_density :
    f.ud z * p.M z + 2 * scal (p.G z) (f.ug z) = 0 := by
  have d := (f.dd z).mul (dscal (f.dg z) (f.dg z))
  have e := d.unique ((hasDerivAt_const (0:ℝ) (p.M z)).congr_of_eventuallyEq (f.density z))
  rw [f.g0,f.d0] at e
  rw [show scal (f.ug z) (p.G z) = scal (p.G z) (f.ug z) by unfold scal; ring] at e
  unfold Base.M
  linarith

theorem vary_momentum : f.uw z = f.ug z + f.ud z • p.G z := by
  have e := (f.dw z).unique (((f.dd z).smul (f.dg z)).congr_of_eventuallyEq (f.momentum z))
  simpa only [f.d0,f.g0,one_smul,add_comm] using e

theorem vary_equation : f.uz z = -f.ux z - f.uv z + f.ud z • p.X z := by
  have e := ((f.dd z).smul (f.dz z)).unique
    (((f.dx z).neg.sub (f.dv z)).congr_of_eventuallyEq (f.equation z))
  rw [f.d0,one_smul,f.z0,smul_neg] at e
  rw [← e]
  abel

def linear : Response p where
  U := f.ux
  V := f.uv
  W := f.uw
  d := f.ud
  dx := by
    intro x
    rw [f.vary_momentum,add_sub_cancel_right]
    exact f.crossX x
  dw := by
    intro x
    rw [← f.vary_equation]
    exact f.crossW x
  proj := by
    intro x
    rw [f.vary_momentum]
    have h := f.vary_density x
    simp only [Base.M,scal,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul] at h ⊢
    linarith

end Variation

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Variation.linear

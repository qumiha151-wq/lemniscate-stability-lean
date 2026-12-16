import Migration.WavePrimitives

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Inverse
variable (p : Base) (v : ℝ → ℂ)

def tangent (x : ℝ) := scal (p.G x) (v x)
def normal (x : ℝ) := area (p.G x) (v x)
def q := adjust (tangent p v)
def y (x : ℝ) := q p v x / p.M x - normal p v x / (2*p.δ)
def j (x : ℝ) := -p.sine x * y p v x
def k (x : ℝ) := p.cosine x * y p v x

/-- Three scalar tests on the prescribed right hand side. -/
def compatible : Prop :=
  int (tangent p v) T = 0 ∧ int (j p v) T = 0 ∧ int (k p v) T = 0

variable {v}
theorem smooth_tangent (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (tangent p v) :=
  ((Complex.reCLM.contDiff.comp p.smooth).mul (Complex.reCLM.contDiff.comp h)).add
    ((Complex.imCLM.contDiff.comp p.smooth).mul (Complex.imCLM.contDiff.comp h))
theorem smooth_normal (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (normal p v) :=
  ((Complex.reCLM.contDiff.comp p.smooth).mul (Complex.imCLM.contDiff.comp h)).sub
    ((Complex.imCLM.contDiff.comp p.smooth).mul (Complex.reCLM.contDiff.comp h))
theorem smooth_q (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (q p v) :=
  smooth_adjust (smooth_tangent p h)
theorem smooth_y (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (y p v) :=
  ((smooth_q p h).div p.smoothM (fun z => (p.positive z).ne')).sub
    ((smooth_normal p h).div_const _)
theorem smooth_j (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (j p v) :=
  p.smoothS.neg.mul (smooth_y p h)
theorem smooth_k (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (k p v) :=
  p.smoothC.mul (smooth_y p h)
theorem dq (h : ContDiff ℝ ∞ v) (x : ℝ) :
    HasDerivAt (q p v) (tangent p v x) x :=
  (apply_int (smooth_tangent p h).continuous x).sub_const _

theorem mp : Function.Periodic p.M T := by
  intro z
  unfold Base.M T
  rw [p.periodic z]
theorem cp : Function.Periodic p.cosine T := by
  intro z
  unfold Base.cosine Base.M T
  rw [p.periodic z]
theorem sp : Function.Periodic p.sine T := by
  intro z
  unfold Base.sine Base.M T
  rw [p.periodic z]

theorem qperiod (h : ContDiff ℝ ∞ v) (per : Function.Periodic v T)
    (c : compatible p v) : Function.Periodic (q p v) T := by
  have tp : Function.Periodic (tangent p v) T := by
    intro z
    unfold tangent
    rw [per z]
    unfold T
    rw [p.periodic z]
  have u := close (smooth_tangent p h).continuous tp c.1 0
  intro z
  have e := u z
  simp only [anchored,zero_add] at e
  unfold q adjust
  rw [e]

theorem yperiod (h : ContDiff ℝ ∞ v) (per : Function.Periodic v T)
    (c : compatible p v) : Function.Periodic (y p v) T := by
  intro z
  unfold y normal
  rw [qperiod p h per c z, mp p z,per z]
  unfold T
  rw [p.periodic z]

end Inverse

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Inverse.qperiod

import Migration.WaveEnds

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave.Plane.Inverse
namespace MigrationGeometry.Wave.Plane.Tip
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {p : Base} {v : ℝ → ℂ}

structure Inputs (p : Base) (v : ℝ → ℂ) : Prop extends Axes p where
  sm : ContDiff ℝ ∞ v
  per : Function.Periodic v T
  mom : moments p v

def H (p : Base) (v : ℝ → ℂ) (x : ℝ) :=
  (q p v x - q p v 0 - int (mx p v) x)/(2*p.δ)
def J (p : Base) (v : ℝ → ℂ) (x : ℝ) := q p v x - p.δ * H p v x
def Z (p : Base) (v : ℝ → ℂ) := int (my p v)
def P (p : Base) (v : ℝ → ℂ) := forward p v (-(tilt p v)/2)

namespace Inputs
variable (d : Inputs p v)
include d

theorem perX : Function.Periodic (int (mx p v)) T := by
  have l : Function.Periodic (mx p v) T := by
    intro z
    unfold mx
    rw [d.per z,show p.G (z+T) = p.G z from p.periodic z]
  have c : Continuous (mx p v) := Complex.continuous_re.comp
    (p.smooth.continuous.mul d.sm.continuous)
  intro z
  simpa only [anchored,zero_add] using close c l d.mom.2.1 0 z

theorem perZ : Function.Periodic (Z p v) T := by
  have l : Function.Periodic (my p v) T := by
    intro z
    unfold my
    rw [d.per z,show p.G (z+T) = p.G z from p.periodic z]
  have c : Continuous (my p v) := Complex.continuous_im.comp
    (p.smooth.continuous.mul d.sm.continuous)
  intro z
  simpa only [anchored,zero_add,Z] using close c l d.mom.2.2 0 z

theorem perQ : Function.Periodic (q p v) T :=
  qperiod p d.sm d.per ((moment_criterion p d.sm).mpr d.mom)

theorem perP : Function.Periodic (P p v) T :=
  close (smooth_q p d.sm).continuous d.perQ (balanced (smooth_tangent p d.sm).continuous) _

theorem perH : Function.Periodic (H p v) T := by
  intro z
  unfold H
  rw [d.perQ z,d.perX z]

theorem perJ : Function.Periodic (J p v) T := by
  intro z
  unfold J
  rw [d.perQ z,d.perH z]

theorem dP (x : ℝ) : HasDerivAt (P p v) (q p v x) x := df p _ d.sm x

theorem dZ (x : ℝ) : HasDerivAt (Z p v)
    (p.δ * Real.cos x * (v x).re - Real.sin x * (v x).im) x := by
  have c : Continuous (my p v) := Complex.continuous_im.comp
    (p.smooth.continuous.mul d.sm.continuous)
  convert apply_int c x using 1 <;> try rfl
  rw [my,Complex.mul_im,d.gr,d.gi]
  ring

theorem dH (x : ℝ) : HasDerivAt (H p v) (Real.cos x * (v x).im) x := by
  have c : Continuous (mx p v) := Complex.continuous_re.comp
    (p.smooth.continuous.mul d.sm.continuous)
  have z := (((dq p d.sm x).sub_const (q p v 0)).sub (apply_int c x)).div_const (2*p.δ)
  convert z using 1 <;> try rfl
  rw [eq_div_iff (mul_pos (by norm_num : (0:ℝ) < 2) p.pos).ne',
    mx,Complex.mul_re,tangent,scal,d.gi]
  ring

theorem dJ (x : ℝ) : HasDerivAt (J p v) (-Real.sin x * (v x).re) x := by
  convert (dq p d.sm x).sub ((d.dH x).const_mul p.δ) using 1 <;> try rfl
  rw [tangent,scal,d.gr,d.gi]
  ring
end Inputs

end MigrationGeometry.Wave.Plane.Tip
#print axioms MigrationGeometry.Wave.Plane.Tip.Inputs.dH
#print axioms MigrationGeometry.Wave.Plane.Tip.Inputs.dJ

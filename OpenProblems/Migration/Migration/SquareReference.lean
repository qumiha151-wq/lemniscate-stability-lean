import Migration.SquareField
import Migration.SquareTube

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow PhysicalModes
open NormalJacobi
namespace Square


variable {Y : ℝ → ℂ} {σ : ℝ}

def shifted (c v w : Field Y σ) (eq : v.grad = w.val) : Field Y σ where
  val := fun x => c.val x + 7/2*v.val x*w.val x
  grad := fun x => c.grad x + 7/2*((w.val x)^2 + v.val x*w.grad x)
  rate := fun x => corrected_deriv (c.rate x) (by rw [←eq]; exact v.rate x) (w.rate x)
  cont := c.cont.add (continuous_const.mul ((w.continuous.pow 2).add (v.continuous.mul w.cont)))
  ends := by rw [c.ends,v.ends,w.ends]

/-- Transport a witness for a reference curve to the true geometry.
Only the reference requires a second curvature derivative in this test. -/
theorem certificate_from_reference (pos : 0 < σ) (a b c v w : Field Y σ) (eq : v.grad = w.val)
    {m : ℝ}
    (h₀ : ∀ x ∈ Icc 0 period,
      m+|riccati01 (b.grad x) (c.val x) (b.val x) (a.val x)| ≤
        riccati00 (v.val x) (w.val x) (w.grad x) (c.grad x) (b.val x))
    (h₁ : ∀ x ∈ Icc 0 period,
      m+|riccati01 (b.grad x) (c.val x) (b.val x) (a.val x)| ≤
        riccati11 (v.val x) (a.grad x) (b.val x) (a.val x))
    (tube : ∀ x ∈ Icc 0 period,
      let V := σ*curvature Y x
      let W := σ^2*curvatureGradient Y x
      let d := |7*(V*W-v.val x*w.val x)|/2
      (5/2)*(V^2-(v.val x)^2)+d ≤ m ∧
      (W^2-(w.val x)^2)/2-(5/4)*(V^4-(v.val x)^4)+d ≤ m) :
    Nonempty (Certificate Y σ) :=
  ⟨⟨pos,a,b,shifted c v w eq,fun x hx => from_tube (h₀ x hx) (h₁ x hx)
    (tube x hx).1 (tube x hx).2⟩⟩

end Square

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.certificate_from_reference

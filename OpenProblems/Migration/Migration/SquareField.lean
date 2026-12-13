import Migration.SquareIdentity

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


/-- Coefficients are differentiated in arclength divided by σ.
Only endpoint matching is needed, and no time derivative is used. -/
structure Field (Y : ℝ → ℂ) (σ : ℝ) where
  val : ℝ → ℝ
  grad : ℝ → ℝ
  rate : ∀ x, HasDerivAt val (speed Y x / σ * grad x) x
  cont : Continuous grad
  ends : val period = val 0

variable {Y : ℝ → ℂ} {σ : ℝ}

theorem Field.continuous (a : Field Y σ) : Continuous a.val :=
  continuous_iff_continuousAt.mpr (fun x => (a.rate x).continuousAt)

structure Certificate (Y : ℝ → ℂ) (σ : ℝ) where
  pos : 0 < σ
  a : Field Y σ
  b : Field Y σ
  c : Field Y σ
  matrix : ∀ x ∈ Icc 0 period, margin (σ*curvature Y x)
    (σ^2*curvatureGradient Y x) (a.val x) (b.val x) (c.val x) (a.grad x) (b.grad x) (c.grad x)

def total (p : Certificate Y σ) (z q : Field Y σ) (x : ℝ) :=
  quadraticRate (p.a.val x) (p.b.val x) (p.c.val x)
    (p.a.grad x) (p.b.grad x) (p.c.grad x) (z.val x) (q.val x) (q.grad x)

theorem total_cont (p : Certificate Y σ) (z q : Field Y σ) :
    Continuous (total p z q) := by
  have a := p.a.continuous
  have b := p.b.continuous
  have c := p.c.continuous
  have d := p.a.cont
  have e := p.b.cont
  have f := p.c.cont
  have u := z.continuous
  have v := q.continuous
  have w := q.cont
  unfold total quadraticRate
  fun_prop

/-- The auxiliary derivative vanishes after integration even in
a nonuniform spatial parameter. -/
theorem zero_flux (p : Certificate Y σ) (z q : Field Y σ) (link : z.grad = q.val)
    (cs : Continuous (speed Y)) :
    (∫ x in (0:ℝ)..period, total p z q x * speed Y x) = 0 := by
  let H := fun x => σ * (p.c.val x * (z.val x)^2 + 2*p.b.val x*z.val x*q.val x +
    p.a.val x*(q.val x)^2)
  have dh (x : ℝ) : HasDerivAt H (total p z q x * speed Y x) x := by
    have d := ((((p.c.rate x).mul ((z.rate x).pow 2)).add
      ((((p.b.rate x).const_mul 2).mul (z.rate x)).mul (q.rate x))).add
      ((p.a.rate x).mul ((q.rate x).pow 2))).const_mul σ
    apply d.congr_deriv
    rw [link]
    simp only [total,quadraticRate,Pi.pow_apply,Pi.mul_apply]
    field_simp [p.pos.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dh x)
    (((total_cont p z q).mul cs).intervalIntegrable ..)]
  simp only [H,p.a.ends,p.b.ends,p.c.ends,z.ends,q.ends,sub_self]

end Square

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.zero_flux

import Migration.LocalStress
import Migration.LocalTangent
import Migration.LocalStart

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

open Flow GeometricRate ProjectedAngle


namespace LocalRate


/-- One tolerance suffices for the spatial truncation and all three
residual checks. Its units are normalized to the time panel. -/
def tol : ℝ := 1/10^8

structure Approx (S : ℝ) (f v w : ℝ → ℝ) where
  A : ℝ
  B : ℝ
  d₁ : ℝ
  d₂ : ℝ
  first : ∀ x ∈ Icc 0 period, |iteratedDeriv 1 f x - v x| ≤ d₁
  second : ∀ x ∈ Icc 0 period, |iteratedDeriv 2 f x - w x| ≤ d₂
  vs : ∀ x ∈ Icc 0 period, |v x| ≤ A
  ws : ∀ x ∈ Icc 0 period, |w x| ≤ B
  energy : S*(d₂*(2*B+d₂)+2*d₁*(A+d₁)^3) ≤ tol
  product : S*(d₁*(B+d₂)+A*d₂) ≤ tol

def trialH (S : ℝ) (v w : ℝ → ℝ) (x : ℝ) := S*(w x^2-v x^4/2)

variable {S : ℝ} {f v w K V H q : ℝ → ℝ} {W : ℝ → ℂ}

theorem Approx.stress_bound (a : Approx S f v w) (hs : 0 < S) (x : ℝ)
    (hx : x ∈ Icc 0 period) : |S*stress f x-trialH S v w x| ≤ tol := by
  rw [trialH,← mul_sub,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (stress_interp (a.first x hx) (a.second x hx)
    (a.vs x hx) (a.ws x hx)) hs.le).trans a.energy

theorem Approx.product_bound (a : Approx S f v w) (hs : 0 < S) (x : ℝ)
    (hx : x ∈ Icc 0 period) :
    |S*(iteratedDeriv 1 f x*iteratedDeriv 2 f x)-S*(v x*w x)| ≤ tol := by
  rw [← mul_sub,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (product_interp (a.first x hx) (a.second x hx)
    (a.vs x hx) (a.ws x hx)) hs.le).trans a.product

/-- Composition of the stress, primitive, and tangent errors.
In particular, the true trigonometric direction is never multiplied
by the high-degree approximate stress in the certificate. -/
theorem approximation (a : Approx S f v w) (hs : 0 < S) (sf : ContDiff ℝ ∞ f)
    (cH : Continuous H) (eq : H = trialH S v w) (k0 : average K = 0)
    (dk : ∀ x ∈ Icc 0 period, HasDerivAt K (H x - average H) x)
    (cv : Continuous V)
    (rounding : ∀ x ∈ Icc 0 period, |K x - S*(v x*w x) - V x| ≤ tol)
    (cap : ∀ x ∈ Icc 0 period, |V x| ≤ 1)
    (dq : Differentiable ℝ q) (dw : Differentiable ℝ W)
    (start : ‖W 0 - direction (q 0)‖ ≤ tol+tol)
    (err : ∀ x ∈ Icc 0 period,
      ‖deriv W x - ((deriv q x:ℝ):ℂ)*Complex.I*W x‖ ≤ tol)
    (phase : ∀ x ∈ Icc 0 period, |f x - (q x + Real.pi)| ≤ tol) :
    |S*logRate f - average H| ≤ tol ∧
      |S*(centerRate f).im + average (fun x => V x*(W x).im)| ≤ 26*tol := by
  subst H
  have e := a.stress_bound hs
  have u := local_scalarU sf cH e (P:=fun x => S*(v x*w x)) (a.product_bound hs) k0 dk
  have close (x : ℝ) (hx : x ∈ Icc 0 period) :
      |S*scalarU f x - V x| ≤ 14*tol+tol+tol :=
    (abs_sub_le _ (K x - S*(v x*w x)) _).trans (add_le_add (u x hx) (rounding x hx))
  refine ⟨local_logRate sf cH e, (center_transport dq dw start err phase sf cv close cap).trans ?_⟩
  exact le_of_eq (by ring)

/-- Margins are fixed, independent of the width, the number of spatial
frequencies and the degree in time. -/
theorem pass_point {l r a b e t B : ℝ}
    (hl : |l-a| ≤ tol) (hr : |r+b| ≤ 26*tol)
    (eng : |a+e| ≤ 1/100000) (drift : a*B-b-t ≤ -(4/10^7))
    (cap : |B| ≤ 1) : |l+e| ≤ 1/50000 ∧ r+l*B ≤ t := by
  have g : |(l-a)*B| ≤ tol := by
    rw [abs_mul]
    exact (mul_le_mul hl cap (abs_nonneg _) ((abs_nonneg _).trans hl)).trans_eq (mul_one _)
  have k := abs_le.mp hl
  have h := abs_le.mp eng
  have y := (abs_le.mp hr).2
  have z := (abs_le.mp g).2
  unfold tol at k y z
  constructor
  · rw [abs_le]; constructor <;> linarith only [k.1,k.2,h.1,h.2]
  · linarith only [y,z,drift]

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.Approx.stress_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.Approx.product_bound
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.approximation
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.pass_point

import Migration.ResponseGrowth
import Migration.RiccatiSpectralBound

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


/-- Three entries of the symmetric matrix. The two geometric inputs
are scaled curvature and its first scaled arclength derivative. -/
def m00 (v w c₁ b : ℝ) := 1-w^2/2+5/4*v^4+c₁-b^2
def m01 (v w b₁ c b a : ℝ) := b₁+c-b*a-7/2*v*w
def m11 (v a₁ b a : ℝ) := -(5/2)*v^2+a₁+2*b-a^2

def Positive (q r t : ℝ) : Prop := 0 ≤ q ∧ 0 ≤ t ∧ r^2 ≤ q*t

theorem Positive.quad {q r t : ℝ} (p : Positive q r t) (x y : ℝ) :
    0 ≤ q*x^2+2*r*x*y+t*y^2 := by
  obtain ⟨hq,ht,h⟩ := p
  rcases hq.eq_or_lt with e|l
  · rw [←e,zero_mul] at h
    have er : r = 0 := by nlinarith
    rw [←e,er]
    simpa using mul_nonneg ht (sq_nonneg y)
  · apply nonneg_of_mul_nonneg_right _ l
    nlinarith only [sq_nonneg (q*x+r*y),mul_le_mul_of_nonneg_right h (sq_nonneg y)]

def margin (v w a b c a₁ b₁ c₁ : ℝ) :=
  Positive (m00 v w c₁ b) (m01 v w b₁ c b a) (m11 v a₁ b a)

def quadraticRate (a b c a₁ b₁ c₁ x y z : ℝ) :=
  c₁*x^2 + 2*c*x*y + 2*b₁*x*y + 2*b*y^2 + 2*b*x*z + a₁*y^2 + 2*a*y*z

theorem complete {v w a b c a₁ b₁ c₁ : ℝ} (p : margin v w a b c a₁ b₁ c₁)
    (x y z : ℝ) :
    reducedForm v w x y z ≤ x^2 + quadraticRate a b c a₁ b₁ c₁ x y z := by
  have q := Positive.quad p x y
  unfold m00 m01 m11 at q
  unfold reducedForm quadraticRate
  linarith only [q,sq_nonneg (z+b*x+a*y)]

theorem rescale (s v w x y z : ℝ) :
    reducedForm (s*v) (s^2*w) x (s*y) (s^2*z) = s^4*reducedForm v w x y z := by
  unfold reducedForm
  ring

end Square

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Positive.quad
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.complete
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.rescale

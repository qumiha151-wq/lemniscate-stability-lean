import SolitonClassification.Gap.WeightedForce

/-! # Exact second-order law with an explicit pitch-dependent error -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential
namespace Support
variable (s : Support)


def perturbed (t : ℝ) := s.firstEnergy t-s.remedy t
def perturbation (t : ℝ) := s.shiftForce t-s.consumed t

theorem perturbed_d (t : ℝ) :
    HasDerivAt s.perturbed ((s.σ t:ℂ)*s.p.D*s.phase t*s.weight t*
      (s.second t+s.perturbation t)) t := by
  apply ((s.firstEnergy_d t).sub (s.remedy_d t)).congr_deriv
  rw [perturbation]
  ring

def part₁ (t : ℝ) := coord (s.A.sample f₁ t) (s.A.sample g₁ t)
def part₂ (t : ℝ) := coord (s.A.sample f₂ t) (s.A.sample g₂ t)

theorem raw_argument (t : ℝ) :
    s.A.argument s.ε t=s.phase t*
      ((s.A.w t:ℂ)*(3*γ+s.point t^2)+s.ε*s.part₁ t+s.weight t*s.part₂ t) := by
  have h : coord (f₀ (s.A.x t) (s.A.y t)) (g₀ (s.A.x t) (s.A.y t)) =
      3*γ+s.point t^2 := by
    unfold point f₀ g₀
    apply Complex.ext <;> simp [coord,sq] <;> ring
  rw [←h,part₁,part₂,←coord_scale,←coord_scale,←coord_scale,←coord_add,←coord_add]
  rfl

def localPair (t : ℝ) : ℂ :=
  (s.A.w t:ℂ)*(3*γ*s.p.D+s.point t^2)+
    s.p.D*(s.ε*s.part₁ t+s.weight t*(s.part₂ t-s.liftForce t))

theorem factor (t : ℝ) : s.perturbed t=s.phase t*s.localPair t := by
  rw [perturbed,firstEnergy,remedy,s.raw_argument,squareTerm,localPair]
  ring

end Support

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.perturbed_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Support.factor

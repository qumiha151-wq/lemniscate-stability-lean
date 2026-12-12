import SolitonClassification.FrozenSign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open Filter Set Real
open scoped Topology
namespace ClosedSimilarity.FrozenStress
/-- A frozen orbit with a lift of the positive incoming unstable branch.
The final field only describes the germ at negative infinity. -/
structure Incoming (z : Orbit) where
  θ : ℝ → ℝ
  dθ (x : ℝ) : HasDerivAt θ (z.k x) x
  fs (x : ℝ) : z.f x = sin (θ x)
  gc (x : ℝ) : z.g x = cos (θ x)
  angle : Tendsto θ atBot (𝓝 0)
  curv : Tendsto z.k atBot (𝓝 0)
  slope : Tendsto z.v atBot (𝓝 0)
  germ : ∀ᶠ x in atBot, 0 < θ x ∧ 0 < z.k x ∧ θ x < π

namespace Incoming
variable {z : Orbit} (u : Incoming z)

def arc (x : ℝ) : Prop := ∀ t ≤ x, 0 < u.θ t ∧ u.θ t ≤ π ∧ 0 < z.k t
def low (x : ℝ) : ℝ := 4/3 * (cos (u.θ x/2) - z.g x)
def high (x : ℝ) : ℝ := 1 - z.g x

end Incoming
end ClosedSimilarity.FrozenStress

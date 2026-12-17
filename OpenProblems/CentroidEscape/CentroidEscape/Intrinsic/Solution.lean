import CentroidEscape.Intrinsic.State
import CentroidEscape.Intrinsic.ColumnA
import CentroidEscape.Intrinsic.ColumnB
import CentroidEscape.Intrinsic.ColumnC
import CentroidEscape.Intrinsic.Anchors

/-! The unconditional smooth free elastic flow with an escaping centroid. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Data
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 8192

theorem checked : Sound model where
  main := ⟨center_mass,center_residual,mean⟩
  left := ⟨dirA_mass,dirA_residual⟩
  mid := ⟨dirB_mass,dirB_residual⟩
  right := ⟨dirC_mass,dirC_residual⟩

end Data

end

section

open Real

/-- An immersed smooth periodic curve with strictly normal free elastic
velocity and a centroid coordinate tending to positive infinity. -/
theorem centroid_escape :
    ∃ L c : ℝ, 0 < L ∧ L ≤ 15/2 ∧ 1/60 < c ∧
      ∃ γ : ℝ → ℝ → Plane,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.1 p.2) {p | -1/4 < p.1} ∧
      (∀ t, Function.Periodic (γ t) (2*L) ∧ ContDiff ℝ ∞ (γ t)) ∧
      (∀ t, 0 ≤ t → ∀ s, 0 < ‖deriv (γ t) s‖) ∧
      (∀ t, 0 ≤ t → ∀ s, HasDerivAt (fun r => γ r s)
        ((-curveElasticForce (γ t) s) • curveUnitNormal (γ t) s) t) ∧
      (∀ t, 0 ≤ t → curveCentroidX (2*L) (γ t) = (1+4*t)^(1/4:ℝ) * c) ∧
      Tendsto (fun t => curveCentroidX (2*L) (γ t)) atTop atTop :=
  via_integers Data.checked Data.close Data.sample

end

end CentroidEscape.Intrinsic

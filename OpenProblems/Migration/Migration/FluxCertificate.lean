import Migration.FluxMoment
import Migration.FluxSquare
import Migration.FluxWire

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


open AngularPiece

/-- Four finite coefficient tests suffice for the analytic inputs. -/
structure Estimates (S : ℝ) (F : Series) (b : Account) : Prop where
  moment_bound : moment (loadS S F) ≤ b.A^2
  first : Bounded (dx F) b.V
  second : Bounded (dx (dx F)) b.W
  third : Bounded (dx (dx (dx F))) b.J

theorem Estimates.inputs {p : AngularPiece} {F : Series} {b : Account}
    (e : Estimates p.S F b)
    (hf : ∀ s x, p.f s x = realVal F (1-2*s/p.S) x + Real.pi) :
    p.Inputs b := by
  have hy (s : ℝ) (hs : s ∈ Icc 0 p.S) : |1-2*s/p.S| ≤ 1 := by
    have u : 2*s/p.S ≤ 2 := (div_le_iff₀ p.size).mpr (by linarith [hs.2])
    have v : 0 ≤ 2*s/p.S := div_nonneg (by linarith [hs.1]) p.size.le
    rw [abs_le]
    constructor <;> linarith
  refine ⟨(defect_moment hf).trans_le e.moment_bound,?_,?_,?_⟩
  · intro s hs x _
    rw [show iteratedDeriv 1 (p.f s) = _ from jet_eq (hf s) 0]
    exact e.first.bound (hy s hs) x
  · intro s hs x _
    rw [show iteratedDeriv 2 (p.f s) = _ from jet_eq (hf s) 1]
    exact e.second.bound (hy s hs) x
  · intro s hs x _
    rw [show iteratedDeriv 3 (p.f s) = _ from jet_eq (hf s) 2]
    exact e.third.bound (hy s hs) x

end LocalRate


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.Estimates.inputs

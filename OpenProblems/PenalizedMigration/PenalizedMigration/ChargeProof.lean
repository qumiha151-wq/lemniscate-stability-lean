import PenalizedMigration.ChargeFinal
import PenalizedMigration.ChargeBoundaryLaw

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

open Parametric GeometricRate Flow ExactInitial.Packed
open AngularPiece.Discount AngularPiece.Discount.Grid.Bounds.ProductTest

variable {x y : Assembly.Boundary}

/-- Contents of the geometric conclusion, in the original time variable. -/
def Migrates (γ : ℝ → ℂ) (lam : ℝ) : Prop :=
  ∃ T : ℝ, 0<T ∧ ∃ X : ℝ → ℝ → ℂ, X 0 = γ ∧
    ContDiffOn ℝ ∞ (Function.uncurry X) (Icc 0 T ×ˢ (univ:Set ℝ)) ∧
    (∀ t ∈ Icc 0 T, Function.Periodic (X t) period ∧ ContDiff ℝ ∞ (X t) ∧
      ∀ x, deriv (X t) x ≠ 0) ∧
    (∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => X s x)
       (-(force (X t) x - lam * curvature (X t) x) • normal (X t) x) (Icc 0 T) t) ∧
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => X s x)
       (-(force (X t) x - lam * curvature (X t) x) • normal (X t) x) t) ∧
    (∀ x, 0 < (X 0 x).im) ∧ ∃ t ∈ Ioo 0 T, ∀ x, (X t x).im < 0

theorem Reaches.classical {γ : ℝ → ℂ} {c lam : ℝ} (p : Reaches γ c lam) :
    Migrates (fun x => (c:ℂ)*γ x) lam := by
  obtain ⟨T,X,d,eq,hi,low⟩ := p
  exact ⟨T,d.pos,X,funext eq,d.smooth,d.slices,fun _ ht => d.law_closed ht,d.law,hi,low⟩

/-- One shape works at every positive penalty. A sufficiently small scale
can be chosen uniformly for a bounded range of penalties. -/
theorem all_penalties (p : Assembly.Chain 0 454 x y) (e : Assembly.Endpoints x y) :
    ∃ a : ℝ, Seed.Root a ∧ ∀ lam : ℝ, 0 < lam →
      ∃ c : ℝ, 0<c ∧ Migrates (fun x => (c:ℂ)*Seed.curve27 a x) lam := by
  obtain ⟨a,g,q⟩ := crossing p e
  refine ⟨a,g,?_⟩
  intro lam hl
  obtain ⟨c,hc,m⟩ := q lam hl
  exact ⟨c,hc,m.classical⟩

theorem free_normal (p : Assembly.Chain 0 454 x y) (e : Assembly.Endpoints x y) :
    ∃ a : ℝ, Seed.Root a ∧ Migrates (Seed.curve27 a) 0 := by
  obtain ⟨a,g,ε,hε,d⟩ := window p e
  refine ⟨a,g,?_⟩
  simpa only [Complex.ofReal_one,one_mul] using
    (d 1 0 zero_lt_one (by simpa only [zero_mul,abs_zero] using hε)).classical

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.Reaches.classical
#print axioms MigrationGeometry.RestartDuhamel.Charge.all_penalties
#print axioms MigrationGeometry.RestartDuhamel.Charge.free_normal

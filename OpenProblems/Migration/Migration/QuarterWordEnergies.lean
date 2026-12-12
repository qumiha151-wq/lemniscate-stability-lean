import Migration.QuadraticWordU
import Migration.QuadraticWordQ
import Migration.QuadraticWordM
import Migration.QuadraticWordR
import Migration.QuadraticWordBounds

/-! Only three explicit squared-energy comparisons remain for the first
archive. There are no existential witness choices in those tests. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.RestartDuhamel Laurent
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
set_option maxHeartbeats 1200000

def approxSquare : Series := arrayAt 53 listU
def approxPrim : Series := arrayAt 41 listQ
def approxMean : Series := arrayAt 41 listM
def approxResidual : Series := arrayAt 20 listR

theorem residual_cost : mass approxResidual ≤ 42 :=
  (checkedR.bound 20).trans (by norm_num)

def firstEnergy : Prop := squareMass (squareSeries-approxSquare) ≤ 1/10^24
def secondEnergy : Prop :=
  squareMass (stressAt approxSquare-approxMean-dx approxPrim) ≤ 1/10^12
def thirdEnergy : Prop := squareMass (forcingAt approxSquare approxPrim-approxResidual) ≤ 1/10^6

theorem verified_words (a : firstEnergy) (b : secondEnergy) (c : thirdEnergy) :
    QuadraticTest approxSquare approxPrim approxMean approxResidual :=
  ⟨checkedU.box 53,checkedQ.box 41,checkedM.box 41,checkedR.box 20,
    checkedQ.zero 41,a,b,c,residual_cost⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent PhysicalModes OneSided Quarter ExactInitial
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords

theorem solution_of_three_energies {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (e₁ : firstEnergy) (e₂ : secondEnergy) (e₃ : thirdEnergy) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Set.Icc (0:ℝ) duration) (s : Set.Icc (0:ℝ) (4*duration)),
        s.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z s-slice (archivePath i) t)‖≤budget (i+1) :=
  solution_of_quadratic D ab per start (verified_words e₁ e₂ e₃)

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords.residual_cost
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.solution_of_three_energies

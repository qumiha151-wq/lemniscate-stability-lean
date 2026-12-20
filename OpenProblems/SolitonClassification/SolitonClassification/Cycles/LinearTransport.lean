import SolitonClassification.Cycles.GeometricLimits

/-! # Linear transport of magnified differences on every subsequence -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Carries (A : E →L[ℝ] E) (x y : ℕ → E) : Prop :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ (c : ℕ → ℝ) (u : E),
    Tendsto (fun n => c n • x (φ n)) atTop (𝓝 u) →
      Tendsto (fun n => c n • y (φ n)) atTop (𝓝 (A u))

namespace Carries

variable {A B : E →L[ℝ] E} {x y z : ℕ → E}

theorem apply (h : Carries A x y) {c : ℕ → ℝ} {u : E}
    (i : Tendsto (fun n => c n • x n) atTop (𝓝 u)) :
    Tendsto (fun n => c n • y n) atTop (𝓝 (A u)) :=
  h id tendsto_id c u i

theorem refl (x : ℕ → E) : Carries 1 x x := fun _ _ _ _ h => h

theorem comp (g : Carries B y z) (f : Carries A x y) : Carries (B*A) x z :=
  fun φ i c u l => g φ i c _ (f φ i c u l)

theorem add (f : Carries A x y) (g : Carries B x z) :
    Carries (A+B) x (fun n => y n+z n) := by
  intro φ i c u l
  simp_rw [smul_add]
  exact (f φ i c u l).add (g φ i c u l)

theorem congr (h : Carries A x y) (w : y=ᶠ[atTop] z) : Carries A x z := by
  intro φ i c u l
  apply (h φ i c u l).congr'
  filter_upwards [i.eventually w] with n b
  rw [b]

end Carries

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.Carries.add

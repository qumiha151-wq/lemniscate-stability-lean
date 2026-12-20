import SolitonClassification.Reflection.SequenceShooting

/-! # The partial inverse divides each component by its own slope -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Shooting
open Family.Pointwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (Z × ℝ)} {F : Z × ℝ → Data ℝ} {a : Z} {b : ℝ}

theorem multiplier_unit (T : Data ℝ →L[ℝ] Data ℝ) (f : Data ℝ)
    (k : ∀ (y : Data ℝ) (n : Index), T y n=y n*f n) (h : ∀ n, f n≠0) :
    IsUnit T := by
  let g : Data ℝ := ⟨_,f.continuous.inv₀ h⟩
  let W := ContinuousLinearMap.mul ℝ (Data ℝ) g
  refine ⟨⟨T,W,?_,?_⟩,rfl⟩
  · ext y n
    change T (W y) n=y n
    rw [k]
    change (f n)⁻¹*y n*f n=y n
    field_simp [h n]
  ext y n
  change (f n)⁻¹*T y n=y n
  rw [k]
  field_simp [h n]

def start (ρ : Data Index) (F : Z × ℝ → Data ℝ) (a : Z) (b : ℝ) : Base Z × Data ℝ :=
  ((a,(F (a,b)).comp ρ),constant b)

theorem start_ok (h : (a,b)∈U) (ρ : Data Index) :
    pack (start ρ F a b)∈domain Index U := by
  rintro _ ⟨n,rfl⟩
  exact h

theorem start_regular (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U) (h : (a,b)∈U)
    (ρ : Data Index) (d : ∀ n, slope F a b (ρ n)≠0) :
    ∀ᶠ u in 𝓝 (start ρ F a b), RegularAt (equation ρ F) u := by
  have v := start_ok (F:=F) h ρ
  apply nearby (smooth_near ρ i s v)
  exact multiplier_unit _ ((slope F a b).comp ρ) (partial_value ρ i s v) d

end Shooting

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.start_regular

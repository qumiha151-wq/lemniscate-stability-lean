import LengthGrowth.ActualFlow.ArcAdjust

/-! A small scalar quadratic remainder gives a Lipschitz selection of
corrected data on a ball of radius proportional to 1/R. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

def radius (A : ℝ) := 1 / (8 * A^2)

theorem radius_pos {A : ℝ} (hA : 0 < A) : 0 < radius A := by
  unfold radius
  positivity

def Admissible (R ρ : ℝ) (I : Input) := magnitude R I ≤ ρ/R

theorem SmallError.selection {R δ : ℝ} {E : Input → ℝ} (h : SmallError R δ E) :
    ∃ s : Input → ℝ, (∀ I, magnitude R I ≤ δ →
      |s I| ≤ magnitude R I ∧ s I + E (adjust I (s I)) = 0) ∧
      ∀ I J, magnitude R I ≤ δ → magnitude R J ≤ δ →
        |s I - s J| ≤ magnitude R (I-J) := by
  classical
  have ex (I : Input) : ∃ t, magnitude R I ≤ δ →
      |t| ≤ magnitude R I ∧ t + E (adjust I t) = 0 := by
    by_cases hi : magnitude R I ≤ δ
    · obtain ⟨t,ht⟩ := h.root I hi
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun k => (hi k).elim⟩
  choose s hs using ex
  exact ⟨s,hs,fun I J hi hj => h.stability hi hj (hs I hi).1 (hs J hj).1
    (hs I hi).2 (hs J hj).2⟩

theorem scalar_error {R A : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    {E : Input → ℝ} (h₀ : E 0 = 0)
    (hs : ∀ I J, |E I - E J| ≤ R * (A*magnitude R I + A*magnitude R J) *
      (A*magnitude R (I-J))) : SmallError R (radius A / R) E := by
  refine ⟨h₀,fun I J hi hj => ?_⟩
  have hp : 0 < R := by linarith
  have hn := magnitude_nonneg R (I-J)
  let δ := 2 * (radius A / R)
  have hi' : A*magnitude R I + A*magnitude R J ≤ A*δ + A*δ :=
    add_le_add (mul_le_mul_of_nonneg_left hi hA.le) (mul_le_mul_of_nonneg_left hj hA.le)
  calc
    _ ≤ _ := hs I J
    _ ≤ R * (A*δ + A*δ) * (A*magnitude R (I-J)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' hp.le) (by positivity)
    _ = (1/2) * magnitude R (I-J) := by unfold δ radius; field_simp; ring

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.scalar_error

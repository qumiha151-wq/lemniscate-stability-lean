import LengthGrowth.ActualFlow.ReadRemove
import LengthGrowth.ActualFlow.ReadSmallBall

/-! A general test for a coefficient times an energy-controlled field.
The sensitivity of the coefficient may grow like the square root of R. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}


def readSmall (R w η : ℝ) (f : Forcing → ℝ → ℝ → ℝ) :=
  (∀ g : Forcing, ‖g‖ ≤ 1/R → ∀ᵐ t ∂half,
    MemLp (f g t) 2 (endMeasure (lengthAt R w t))) ∧
  sourceBudget R w η (f 0) ((1/R)/8) ∧
  ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R →
    sourceBudget R w η (f g - f j) (‖g-j‖/8)

theorem read_epsilon (A B X : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ 2* |A| * ε ≤ 1/8 ∧ 2* |A| * ε*(|X| + |B|) ≤ 1/8 := by
  let U := 1 + 2* |A| + 2* |A| * (|X| + |B|)
  have hp : 0 < U := by unfold U; positivity
  have hm : 2* |A| ≤ U :=
    le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))
  have hn : 2* |A| * (|X| + |B|) ≤ U := le_add_of_nonneg_left (by positivity)
  refine ⟨1/8/U,by positivity,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1/8/U)).trans_eq
      (mul_div_cancel₀ _ hp.ne')
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1/8/U)).trans_eq
    (mul_div_cancel₀ _ hp.ne')

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)

theorem absorb {A B ε : ℝ} (f : Forcing → ℝ → ℝ → ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < ε) (hc : 2* |A| * ε ≤ 1/8)
    (hd : 2* |A| * ε*(|readCost K M N (3+J)| + |B|) ≤ 1/8)
    (hs : S.amount 0 ≤ 1/R)
    (hu : ∀ j : Forcing, ‖j‖ ≤ 1/R → Real.sqrt R * S.amount j ≤ ε)
    (hm : ∀ g : Forcing, ‖g‖ ≤ 1/R → ∀ᵐ t ∂half,
      MemLp (f g t) 2 (endMeasure (lengthAt R a.w t)))
    (hz : sourceBudget R a.w η (f 0) (A*ε*(2*S.amount 0)))
    (h : ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R →
      sourceBudget R a.w η (f g - f j) (A * (ε * (2*readCost K M N S.init.C * ‖g-j‖) +
        B * (Real.sqrt R * ‖g-j‖) * (2*S.amount j)))) :
    readSmall R a.w η f := by
  have h₀ := S.nonneg 0
  have hk := (S.domain.bounds S.init.modes).cost_pos S.domain.cost S.init.C
  have hl := (S.domain.cost_le S.init.center).trans (le_abs_self _)
  rw [abs_of_nonneg hA] at hc hd
  rw [abs_of_nonneg hB] at hd
  refine ⟨hm,hz.mono (by positivity) ?_,?_⟩
  · calc
      _ = 2*A*ε*S.amount 0 := by ring
      _ ≤ 1/8*(1/R) := mul_le_mul hc hs h₀ (by norm_num)
      _ = _ := by ring
  intro g j hg hj
  have hn := S.nonneg j
  refine (h g j hg hj).mono (by positivity) ?_
  calc
    _ = 2*A*(ε*readCost K M N S.init.C + B*(Real.sqrt R*S.amount j))*‖g-j‖ := by ring
    _ ≤ 2*A*(ε* |readCost K M N (3+J)| + B*ε)*‖g-j‖ := by
      have hu' := hu j hj
      gcongr
    _ = 2*A*ε*(|readCost K M N (3+J)|+B)*‖g-j‖ := by ring
    _ ≤ 1/8*‖g-j‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    _ = _ := by ring

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.absorb

import LengthGrowth.ActualFlow.ReadRemove
import LengthGrowth.ActualFlow.ReadSmallBall

/-! On a ball of radius 1/R all fourth-order costs are eventually
absorbed. The remaining two estimates see only derivatives up to order two. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)
variable {g j : Forcing} {t : ℝ}

theorem lower_limit (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (η K M N J ρ F T : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      sourceBudget R a.w η (S.low 0) ((1/R)/4) →
      (∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R →
        sourceBudget R a.w η (S.low g - S.low j) (‖g-j‖/4)) →
      ∃! g : Forcing, S.solves (1/R) g := by
  filter_upwards [small_ball ha hw hD η K M N J ρ F T zero_lt_one,
    eventually_ge_atTop (256:ℝ),eventually_ge_atTop (4*topCost D a.w η K M N J)]
      with R hs hl hc S hz hd
  have hp : 0 < R := by linarith
  obtain ⟨hr,hu,_⟩ := hs S
  rw [one_mul] at hu
  have he : 64/R ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
  exact S.lower_criterion ha (by positivity) hr
    ((mul_le_mul he hu (S.nonneg _) (by norm_num)).trans_eq (by ring))
    ((div_le_iff₀ hp).mpr (by linarith)) hz hd

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.lower_limit

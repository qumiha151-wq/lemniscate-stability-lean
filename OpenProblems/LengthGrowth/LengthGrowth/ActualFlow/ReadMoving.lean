import LengthGrowth.ActualFlow.ReadAbsorb
import LengthGrowth.ActualFlow.ReadGapBudget
import LengthGrowth.ActualFlow.ReadAdvection

/-! Both terms caused by the affine change of variables satisfy
the required estimates for all sufficiently large initial lengths. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

theorem gap_small (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (η K M N J ρ F T : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      readSmall R a.w η S.gap := by
  obtain ⟨C,H⟩ := local_control ha
  obtain ⟨ε,he,hc,hd⟩ := read_epsilon (32*gapConstant a C)
    (sensitivity D a.w η K M N J) (readCost K M N (3+J))
  filter_upwards [small_ball ha hw hD η K M N J ρ F T he,
    small_ball ha hw hD η K M N J ρ F T zero_lt_one] with R hu ht S
  obtain ⟨hr,_,hb⟩ := hu S
  have hs := (ht S).2.1
  rw [one_mul] at hs
  have hz : ‖(0:Forcing)‖ ≤ 1/R := by simpa using (S.nonneg 0).trans hs
  have hp := H.pos
  exact S.absorb S.gap (by unfold gapConstant; positivity) S.sensitivity_pos.le
    he hc hd hs (fun j hj => (hb j hj).1)
    (fun _ hg => S.gap_mem ha H (fits hr hg))
    (S.gap_budget ha H (fits hr hz) (hb 0 hz).2)
    (fun g _ hg hj => S.gap_budget_diff ha H (fits hr hg) (fits hr hj) (hb g hg).2)

theorem transport_small (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (hη : 0 < η) (K M N J ρ F T : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      readSmall R a.w η S.transport := by
  obtain ⟨B,hB,hb⟩ := advection_ball ha hw hD hη K M N J ρ F T
  obtain ⟨ε,he,hc,hd⟩ := read_epsilon 1 B (readCost K M N (3+J))
  filter_upwards [small_ball ha hw hD η K M N J ρ F T he,
    small_ball ha hw hD η K M N J ρ F T zero_lt_one,hb ε he] with R hu ht hv S
  obtain ⟨hr,_,hm⟩ := hu S
  obtain ⟨ha',hb'⟩ := hv S
  have hs := (ht S).2.1
  rw [one_mul] at hs
  have hz : ‖(0:Forcing)‖ ≤ 1/R := by simpa using (S.nonneg 0).trans hs
  refine S.absorb S.transport zero_le_one hB.le he hc hd hs (fun j hj => (hm j hj).1)
    (fun g _ => Eventually.of_forall (S.transport_mem g)) ?_ ?_
  · rw [one_mul]
    exact S.transport_budget (fits hr hz) he.le (ha' 0 hz)
  intro g j hg hj
  rw [one_mul]
  exact S.transport_difference (fits hr hg) (fits hr hj) he.le
    (mul_nonneg hB.le (by positivity)) (ha' g hg) (hb' g j hg hj)

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.gap_small
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.transport_small

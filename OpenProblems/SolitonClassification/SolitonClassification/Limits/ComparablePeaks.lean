import SolitonClassification.Limits.ActualReflection

/-! # The maximum normalization pins the stress without locating its peak in phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem same_stress (p p' : Profile) (g : p.slow.Chart) (g' : p'.slow.Chart) :
    ∃ x, W (path p g x)=W (path p' g' x) := by
  have C : Continuous W := by unfold W;fun_prop
  apply intermediate_value_univ₂ (a:=g'.time.symm 0) (b:=g.time.symm 0)
    (C.comp (actual p g).continuous) (C.comp (actual p' g').continuous)
  · change p.slow.w _≤p'.slow.w (g'.time _)
    rw [OrderIso.apply_symm_apply,p'.slow_peak]
    exact p.slow_unit _
  change p'.slow.w _≤p.slow.w (g.time _)
  rw [OrderIso.apply_symm_apply,p.slow_peak]
  exact p'.slow_unit _

theorem same_sign {p p' : ℕ → Profile} {q q' : ℝ}
    (h : q^2=3*γ) (i : q'^2=3*γ)
    (x : Near (fun n => state (p n)) (circle q))
    (y : Near (fun n => state (p' n)) (circle q'))
    (a : ∀ n, 0≤(p n).across 0*(p' n).across 0) : q=q' := by
  have C : Continuous Y := by unfold Y;fun_prop
  have l := (C.tendsto _).comp (x.sample tendsto_id (fun _ => 0))
  have m := (C.tendsto _).comp (y.sample tendsto_id (fun _ => 0))
  have j : 0≤q*q' := ge_of_tendsto (l.mul m) (Eventually.of_forall a)
  have w := γ_pos
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans i.symm) with k|k
  · exact k
  rw [k] at j
  nlinarith

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.same_stress
#print axioms ClosedSimilarity.Limits.Phased.same_sign

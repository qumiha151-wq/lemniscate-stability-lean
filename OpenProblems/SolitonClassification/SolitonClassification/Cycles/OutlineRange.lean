import SolitonClassification.Cycles.AllParameters

/-! # Identify the full image and compare it in Hausdorff distance -/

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
theorem scale_surj {a : ℝ} (h : a≠0) : Function.Surjective (fun x => a*x) :=
  fun y => ⟨y/a,mul_div_cancel₀ _ h⟩

theorem aligned_range (p : Profile) (σ : ℝ) :
    range (fullLap p σ)=range (aligned p σ) :=
  (scale_surj p.length_pos.ne').range_comp _

theorem standard_range {a : ℝ} {N : ℕ} (u : 0<a) (k : totalLength a N≠0) :
    range (standardLap a N)=range (Oval.ellipse a) := by
  have v : Function.Surjective (lens a) := Function.invFun_surjective (length_strict u).injective
  exact (v.comp (scale_surj k)).range_comp (Oval.ellipse a)

theorem compare_image {a σ ε : ℝ} {p : Profile} {N : ℕ}
    (u : 0<a) (k : totalLength a N≠0) (r : 0<ε)
    (h : ∀ t, dist (standardLap a N t) (fullLap p σ t)<ε) :
    Metric.hausdorffDist (range (aligned p σ)) (range (Oval.ellipse a))≤ε := by
  rw [←aligned_range,←standard_range u k]
  apply Metric.hausdorffDist_le_of_mem_dist r.le
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨t,rfl⟩,(dist_comm _ _).trans_le (h t).le⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨_,⟨t,rfl⟩,(h t).le⟩

theorem lap_ne {Y W : ℝ → ℂ} {L : ℝ} {N : ℕ} (i : 0<N)
    (m : EllipseMoments Y W L N) : totalLength (ratio Y) N≠0 := by
  rw [totalLength,←m.length]
  intro z
  have t := m.turns
  rw [z,angle_self] at t
  exact (ne_of_gt (by positivity : 0<(N:ℝ)*(2*π))) t.symm

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.compare_image

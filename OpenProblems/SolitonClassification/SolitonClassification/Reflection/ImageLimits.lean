import SolitonClassification.Reflection.WholePeriods

/-! # Two distinct limits at the same measured stress ratio -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Rings
open Axes Oval

theorem growing_denominators {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∃ (P : ℕ → Journey) (X : ℕ → Profile) (M N : ℕ → ℕ),
      Laps a P M N X ∧ Attains a (angle a) X M N ∧
      TendstoLocallyUniformly (fun j => scene (P j) (X j)) (Oval.trace a) atTop ∧
      Tendsto (fun j => Metric.hausdorffDist (picture (X j)) (annulus a)) atTop (𝓝 0) := by
  obtain ⟨P,X,M,N,s,k⟩ := prescribed i
  exact ⟨P,X,M,N,s,k,local_limit s,full_annulus s k.unbounded⟩

theorem together :
    ∃ (P : ℕ → Journey) (X : ℕ → Profile), Laps target P (fun _ => 1) (fun _ => 2) X ∧
      Tendsto (fun j => (X j).H) atTop atTop ∧
      Tendsto (fun j => (X j).minimumStress) atTop (𝓝 (target^2)) ∧
      TendstoUniformly (fun j => scene (P j) (X j)) (Oval.trace target) atTop ∧
      Tendsto (fun j => Metric.hausdorffDist (picture (X j)) (range (Oval.ellipse target)))
        atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, FirstReturn (X j) j 1 2 ∧ ¬(X j).TwoRoots ∧
        (∀ x : ℝ, InjOn (X j).X (Ico x (x+(X j).c.period))) ∧
        (∀ x : ℝ, (Ico x (x+(X j).c.period) ∩ crossings (X j).c.k).ncard=4*j) := by
  obtain ⟨P,X,s⟩ := selected_laps
  refine ⟨P,X,s,s.peak,s.stress,half_fit s,full_ellipse s ?_,?_⟩
  · filter_upwards [s.rational] with j c
    rw [c.2.2.2];push_cast;ring
  filter_upwards [s.first_nonshort,s.closed,embedded s.toSequence] with j r h y
  refine ⟨r.1,r.2,?_,fun t => ?_⟩
  · obtain ⟨v,e⟩ := h
    rw [e];exact y v
  rw [r.1.counts];ring

end Rings

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.growing_denominators
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Rings.together

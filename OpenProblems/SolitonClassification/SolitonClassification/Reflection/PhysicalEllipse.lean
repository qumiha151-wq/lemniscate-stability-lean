import SolitonClassification.Reflection.LapDuration

/-! # Arclength and whole-image convergence for the same closed pure expanders -/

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

namespace Timing
open Axes Oval

open Rings

structure Converges (a : ℝ) (X : ℕ → Profile) (N : ℕ → ℕ) : Prop where
  peak : Tendsto (fun j => (X j).H) atTop atTop
  ratio : Tendsto (fun j => (X j).minimumStress) atTop (𝓝 (a^2))
  support : ∀ᶠ j in atTop, IsLeast {L | (X j).SupportLap L} (duration (X j) (N j))
  period : Tendsto (fun j => duration (X j) (N j)) atTop (𝓝 (lengthAt a π))
  position : TendstoLocallyUniformly (fun j => track (X j)) (path a) atTop
  gap : ∀ j τ, 0<1-γ ∧ 1-γ≤dist (deriv (track (X j)) τ) (deriv (path a) τ)

theorem measured_convergence {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile}
    (s : Laps a P M N X) : Converges a X N :=
  ⟨s.peak,s.stress,(duration_eq s).mono fun _ h => h.2,duration_limit s,local_arclength s,
    fun _ _ => derivative_gap s.ratio _ _ _⟩

theorem all_ellipses {a : ℝ} (i : a∈Ioo (0:ℝ) 1) :
    ∃ (X : ℕ → Profile) (M N : ℕ → ℕ), Attains a (angle a) X M N ∧ Converges a X N ∧
      Tendsto (fun j => Metric.hausdorffDist (picture (X j)) (annulus a)) atTop (𝓝 0) := by
  obtain ⟨_,X,M,N,s,r,_,k⟩ := growing_denominators i
  exact ⟨X,M,N,r,measured_convergence s,k⟩

theorem embedded_ellipse :
    ∃ X : ℕ → Profile, Converges target X (fun _ => 2) ∧
      Tendsto (fun j => Metric.hausdorffDist (picture (X j)) (range (Oval.ellipse target)))
        atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, FirstReturn (X j) j 1 2 ∧ ¬(X j).TwoRoots ∧
        (∀ x : ℝ, InjOn (X j).X (Ico x (x+(X j).c.period))) ∧
        (∀ x : ℝ, (Ico x (x+(X j).c.period) ∩ crossings (X j).c.k).ncard=4*j) := by
  obtain ⟨_,X,s,_,_,_,k,r⟩ := together
  exact ⟨X,measured_convergence s,k,r⟩

end Timing

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.measured_convergence
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.all_ellipses
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Timing.embedded_ellipse

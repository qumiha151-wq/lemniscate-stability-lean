import SolitonClassification.Limits.InflectionUnit

/-! # Exact counts per limiting period for the physical profiles -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem support_counts {u : ℕ → ℝ} {L : ℝ} (e : Y 0=0)
    (l : Tendsto u atTop (𝓝 L)) (h : ∀ n, 0<u n)
    (f : ∀ n, Function.Periodic (p n).slow.w (u n)) :
    0<L ∧ ∀ s, W s=0 →
      Moments Y W s (s+L) ∧
      ArcLimits p (fun _ => 0) u (kappaStar*radiiMoment Y W s (s+L) 2) ∧
      Tendsto (fun n => (p n).arcBending 0 (u n)/(p n).A^3) atTop
        (𝓝 (minEnergy*radiiMoment Y W s (s+L) 3)) := by
  obtain ⟨r,j⟩ := a.measured_moments e l h f
  refine ⟨r,fun s i => ?_⟩
  obtain ⟨m,b,g⟩ := j s i
  refine ⟨m,?_,g.congr ?_⟩
  · rw [←frequency_chain b]
    exact a.measured tendsto_const_nhds l (Eventually.of_forall fun n => (h n).le)
  intro n
  rw [←Profile.arc_bending_eq]
  rfl

theorem chain_counts {L : ℝ} (e : Y 0=0)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) :
    let s := leftEnd W 0
    0<L ∧ Moments Y W s (s+L) ∧
      ArcLimits p (fun _ => 0) (fun n => (p n).length)
        (kappaStar*radiiMoment Y W s (s+L) 2) ∧
      Tendsto (fun n => (p n).energy) atTop
        (𝓝 (minEnergy*radiiMoment Y W s (s+L) 3)) := by
  obtain ⟨r,m,b,g⟩ := a.closed_moments e l
  refine ⟨r,m,?_,g⟩
  rw [←frequency_chain b]
  exact a.measured tendsto_const_nhds l (Eventually.of_forall fun n => (p n).length_pos.le)

theorem ellipse_counts {L : ℝ} (e : Y 0≠0)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 L)) :
    ∃ q, EllipseMoments Y W L q ∧
      ArcLimits p (fun _ => 0) (fun n => (p n).length)
        (2*q*(1+ratio Y^2)*kappaStar) ∧
      Tendsto (fun n => (p n).energy) atTop
        (𝓝 (γ*((q:ℝ)/omega0*ovalMoment (ratio Y) 3))) := by
  obtain ⟨q,m,g⟩ := a.closed_ellipse e l
  refine ⟨q,m,?_,g⟩
  rw [←m.frequency_eq]
  exact a.measured tendsto_const_nhds l (Eventually.of_forall fun n => (p n).length_pos.le)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.support_counts
#print axioms ClosedSimilarity.Limits.Convergence.chain_counts
#print axioms ClosedSimilarity.Limits.Convergence.ellipse_counts

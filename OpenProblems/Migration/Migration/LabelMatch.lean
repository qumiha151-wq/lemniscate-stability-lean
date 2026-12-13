import Migration.LabelUnique
import Migration.LabelFrame
import Migration.LabelPrimitive

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


variable {Y : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {g : ℝ → ℂ} {f : ℝ → ℝ → ℝ}
  {r : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

variable {Z : ℝ → ℝ → ℂ} {σ : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {M : ℝ → ℝ → ℝ}
  {B C : Members} {A D : ℝ → ℝ → ℝ → ℝ}

/-- No information about the time derivatives of the two panels is required at a join. -/
theorem Frame.matching (p : Frame Y ρ (centreDir f) f r L)
    (q : Frame Z σ (centreDir h) h R M)
    {a b : ℝ} (sc : ρ a = σ b) (ph : f a = h b) :
    r a = R b ∧ L a = M b ∧ liftedPhase (centreDir f) f L a = liftedPhase (centreDir h) h M b := by
  have avg : centreDir f a = centreDir h b := by simp only [centreDir,ph]
  have sp : projectedSpeed ρ (centreDir f) f a = projectedSpeed σ (centreDir h) h b := by
    funext x
    simp only [projectedSpeed,sc,ph,avg]
  have cv : Continuous (projectedSpeed ρ (centreDir f) f a) :=
    p.speed_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have dl := q.slope b
  rw [← sp] at dl
  obtain ⟨er,el⟩ := same_labels cv (p.speed_pos a) (p.zero a) (q.zero b) (p.slope a) dl
    (by rw [p.length,q.length,sp])
  exact ⟨er,el,by rw [liftedPhase,liftedPhase,avg,ph,el]⟩

theorem Frame.join (p : Frame Y ρ (centreDir f) f r L)
    (q : Frame Z σ (centreDir h) h R M)
    (l : FromLaunch (fun s => Y s ∘ L s) r (liftedPhase (centreDir f) f L) B A)
    (m : FromLaunch (fun s => Z s ∘ M s) R (liftedPhase (centreDir h) h M) C D)
    {a b t : ℝ} (sc : ρ a = σ b) (ph : f a = h b) (curve : Y a = Z b) (ht : 0 ≤ t) :
    (B a).position t = (C b).position t := by
  obtain ⟨er,el,ea⟩ := p.matching q sc ph
  have o := m.orbits b
  rw [← er, ← el, ← ea, ← curve] at o
  exact (l.orbits a).position_unique_of_velocity o (p.periodic_curve a) (p.pos a)
    (p.periodic_phase a) (p.phase.comp (contDiff_const.prodMk contDiff_id)) (p.velocity a) ht

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.matching
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Frame.join

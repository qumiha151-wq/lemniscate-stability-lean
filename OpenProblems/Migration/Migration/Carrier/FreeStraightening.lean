import Migration.Carrier.SliceObservables

/-! # From the actual normal velocity law to exponential decay and uniform straightening -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable {U : ℝ → Slice} {X Y : ℝ → ℝ → ℝ} {P t s : ℝ}

theorem Motion.dissipates (m : Motion U P X Y) (e : free U X Y) (p : 0 < t) :
    HasDerivAt (fun r => (U r).energy) (-(U t).loss) t := by
  apply (m.first_variation p).congr_deriv
  rw [loss,← neg_one_mul,← (U t).total_mul]
  congr 1
  funext s
  rw [e t p]; ring

theorem Motion.history (m : Motion U P X Y) (e : free U X Y) : History U P :=
  ⟨fun t p => ((m.track t p).horizontal m.pos).1,fun t p => ((m.track t p).horizontal m.pos).2,
    m.width_cont.continuousOn,m.energy_cont.continuousOn,fun _ => m.dissipates e⟩

theorem Motion.straightens (m : Motion U P X Y) (e : free U X Y) (a : Inside U P) :
    (∃ D ∈ Ico 0 π, barrier D = (U 0).energy * P ∧ 0 < decay P D ∧
      ∀ t ≥ 0, (U t).span ≤ D ∧ (U t).len ≤ P / cos (D/2) ∧
        (U t).energy ≤ (U 0).energy * exp (-decay P D*t)) ∧
    Tendsto (fun t => (U t).energy) atTop (𝓝 0) ∧
    Tendsto (fun t => (U t).span) atTop (𝓝 0) ∧
    Tendsto (fun t => (U t).len) atTop (𝓝 P) ∧
    TendstoUniformly (fun t => (U t).tangent) (fun _ => (1:ℂ)) atTop := by
  have h := m.history e
  obtain ⟨D,d,b,u⟩ := h.path.trapped a
  exact ⟨⟨D,d,b,decay_pos m.pos d,fun t p => ⟨(u t p).1,(u t p).2,
    h.exp_bound d.2 (fun s r => (u s r).1) t p⟩⟩,h.limits a⟩

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.Motion.dissipates
#print axioms MigrationGeometry.Carrier.Slice.Motion.straightens

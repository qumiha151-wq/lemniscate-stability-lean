import Migration.Carrier.TraceInvariants

/-! # Any global regular free evolution of one of the perturbed graphs straightens -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def straightensFrom (t : ℝ) :=
  ∀ (U : ℝ → Slice) (x y : ℝ → ℝ → ℝ), Slice.Motion U step x y → Slice.free U x y →
    (∀ s, x 0 s = (V.graph t s).re) → (∀ s, y 0 s = (V.graph t s).im) →
    Tendsto (fun r => (U r).energy) atTop (𝓝 0) ∧
    Tendsto (fun r => (U r).span) atTop (𝓝 0) ∧
    Tendsto (fun r => (U r).len) atTop (𝓝 step) ∧
    TendstoUniformly (fun r => (U r).tangent) (fun _ => (1:ℂ)) atTop

theorem ground_evolution : ∃ W : Jet, W.Negative ground ∧ mass W.v = 1 ∧ W.jump < 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (W.graph t) ∧
      (∀ s, deriv (W.graph t) s ≠ 0) ∧ W.straightensFrom t := by
  obtain ⟨_,W,n,_,_,u,j,_⟩ := ground_state
  refine ⟨W,n,u,j,?_⟩
  filter_upwards [W.graph_subcritical n j] with t q
  obtain ⟨h,_,_,d,l⟩ := q
  refine ⟨W.graph_smooth n.smooth _,fun s => W.immersed (h s),?_⟩
  intro U x y m f a b
  have v := m.track 0 le_rfl
  rw [funext a,funext b] at v
  obtain ⟨i,k⟩ := v.invariants (W.track n.per h)
  exact (m.straightens f ⟨i.trans_lt d,by rw [k]; exact l⟩).2

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.ground_evolution

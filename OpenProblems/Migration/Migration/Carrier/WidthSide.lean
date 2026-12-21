import Migration.Carrier.GraphWidth

/-! # An oriented eigenfunction gives immersed cells of smaller width -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

theorem graph_smooth (v : ContDiff ℝ ∞ V.v) (t : ℝ) :
    ContDiff ℝ ∞ (V.graph t) :=
  wave_smooth.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul v)).mul
    (contDiff_const.mul T_smooth))

theorem angle_cont (a : ∀ s, 0 < V.along t s) : Continuous (V.angle t) := by
  have x : Continuous (V.along t) := continuous_const.sub
    (continuous_const.mul (k_cont.mul V.cv))
  have y : Continuous (V.across t) := continuous_const.mul V.cu
  exact heading_smooth.continuous.add (Real.continuous_arctan.comp (y.div x fun s => (a s).ne'))

theorem decreasing_side (h : Function.Periodic V.v (2*π)) (n : V.jump < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (V.angle t) ∧ Function.Periodic (V.angle t) (2*π) ∧
      width (V.angle t) < π ∧ ∀ s,
        V.graph t (s+2*π) = V.graph t s + step ∧ deriv (V.graph t) s ≠ 0 ∧
        deriv (V.graph t) s = (‖deriv (V.graph t) s‖:ℂ) *
          Complex.exp ((V.angle t s:ℂ)*Complex.I) := by
  filter_upwards [V.lower_width h n,(V.regular_near h).filter_mono nhdsWithin_le_nhds] with t b a
  refine ⟨V.angle_cont a,V.angle_period h _,b,fun s => ⟨V.graph_shift h _ _,V.immersed (a s),?_⟩⟩
  rw [V.norm_d (a s),(V.graph_d t s).deriv,V.tangent (a s)]

theorem oriented_ground : ∃ V : Jet, V.Negative ground ∧ mass V.v = 1 ∧
    V.jump < 0 ∧ HasDerivAt (fun t => width (V.angle t)) V.jump 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (V.graph t) ∧
      (∀ s, deriv (V.graph t) s ≠ 0) ∧ width (V.angle t) < π := by
  obtain ⟨_,V,h,_,c,u,n,_⟩ := ground_state
  refine ⟨V,h,u,n,V.width_d h.per,?_⟩
  filter_upwards [V.decreasing_side h.per n] with t b
  exact ⟨V.graph_smooth c t,fun s => (b.2.2.2 s).2.1,b.2.2.1⟩

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.decreasing_side
#print axioms MigrationGeometry.Carrier.Jet.oriented_ground

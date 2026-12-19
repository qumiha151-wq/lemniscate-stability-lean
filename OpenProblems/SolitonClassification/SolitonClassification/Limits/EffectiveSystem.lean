import SolitonClassification.Limits.LocalPhase

/-! # The limiting equations on the entire open set of nonzero stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {z : ℕ → Motion} {Y W : ℝ → ℂ} {x : ℝ} (a : Convergence z Y W)
include a


theorem velocity (h : 0<‖W x‖) : HasDerivAt Y (axis W x*γ) x := by
  obtain ⟨c,k⟩ := a.phase_clock h
  rw [←add_zero (axis W x*γ)]
  refine c.average bound_P wave_unit P_d (a.direction h)
    (tendsto_const_nhds (x:=(0:ℂ))) a.point ?_
  filter_upwards [k] with p i
  exact ((z p.1).dY p.2).congr_deriv (i.trans (add_zero _).symm)

theorem stress_rate (h : 0<‖W x‖) :
    HasDerivAt W (-(axis W x^2*conj (Y x)+3*Y x)/6) x := by
  obtain ⟨c,k⟩ := a.phase_clock h
  have r : Tendsto (fun p => (z p.1).D * (z p.1).Y p.2) (focus x) (𝓝 (Y x)) := by
    simpa only [one_mul,Function.comp_apply,focus] using
      (a.gen.comp (tendsto_fst (g:=𝓝 x))).mul (a.pos x)
  have b : ∀ s, HasDerivAt Q (wave s^2-(-1/3)) s := by
    intro s
    apply (Q_d s).congr_deriv
    ring
  have m := c.average (Z:=fun s => wave s^2) bound_Q
    (fun s => by rw [norm_pow,wave_unit,one_pow]) b
    (((a.direction h).pow 2).mul
      (Complex.continuous_conj.continuousAt.tendsto.comp r) |>.div_const 2)
    (r.neg.div_const 2) a.value
  apply HasDerivAt.congr_deriv (m ?_)
  · ring
  filter_upwards [k] with p i
  apply ((z p.1).W_d' p.2).congr_deriv
  dsimp
  rw [i]
  ring

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.velocity
#print axioms ClosedSimilarity.Limits.Convergence.stress_rate

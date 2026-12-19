import SolitonClassification.Limits.MomentSeries

/-! # Period formulas require periodicity of the scalar stress alone -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem period_moments {L : ℝ} (u : 0<L) (w : Function.Periodic (fun t => ‖W t‖) L)
    (g : W s=0) :
    Moments Y W s (s+L) ∧
    (∫ x in (0:ℝ)..L, radius W x)=π/(2*omega0)*radiiMoment Y W s (s+L) 2 ∧
    mass W L=minEnergy*radiiMoment Y W s (s+L) 3 := by
  have k : W (s+L)=0 := norm_eq_zero.mp ((w s).trans (by simp [g]))
  have m := a.moments (by linarith : s≤s+L) g k
  have r : Function.Periodic (radius W) L := w.comp Real.sqrt
  have e : Function.Periodic (fun x => γ*‖W x‖) L := w.comp (fun y => γ*y)
  have i := r.intervalIntegral_add_eq s 0
  have j := e.intervalIntegral_add_eq s 0
  rw [zero_add] at i j
  exact ⟨m,i.symm.trans m.phase,j.symm.trans m.energy⟩

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.period_moments

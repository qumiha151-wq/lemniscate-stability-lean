import SolitonClassification.Limits.MeasuredArcs
import SolitonClassification.Limits.EllipseMoments

/-! # The universal inflection coefficient for diameter chains and ellipses -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def kappaStar : ℝ := √(3*π/8)
theorem kappa_pos : 0<kappaStar := by unfold kappaStar;positivity

theorem kappa_value : √2/cycle*(π/(2*omega0))=kappaStar := by
  have i := omega0_pos
  have j := cycle_pos
  have c : 3*omega0^2*cycle^2=4*π := by
    rw [freq,γ,div_mul_cancel₀ _ (by positivity)]
  apply (sq_eq_sq₀ (by positivity) kappa_pos.le).mp
  rw [kappaStar,Real.sq_sqrt (by positivity),mul_pow,div_pow,
    Real.sq_sqrt (by norm_num),div_pow]
  field_simp
  nlinarith

theorem frequency_chain {Y W : ℝ → ℂ} {L s : ℝ}
    (e : (∫ x in (0:ℝ)..L, radius W x)=π/(2*omega0)*radiiMoment Y W s (s+L) 2) :
    frequency W 0 L=kappaStar*radiiMoment Y W s (s+L) 2 := by
  rw [frequency,e,←mul_assoc,kappa_value]

theorem EllipseMoments.frequency_eq {Y W : ℝ → ℂ} {L : ℝ} {q : ℕ}
    (m : EllipseMoments Y W L q) :
    frequency W 0 L=2*q*(1+ratio Y^2)*kappaStar := by
  rw [frequency,m.phase,←kappa_value]
  ring

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.kappa_value
#print axioms ClosedSimilarity.Limits.EllipseMoments.frequency_eq

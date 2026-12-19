import SolitonClassification.Limits.PeakEnvelope

/-! # The exact energy lower bound from a universal parabola -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def minEnergy := 4*D/3
theorem minEnergy_pos : 0<minEnergy := by have := D_pos;unfold minEnergy;positivity

def polynomial (t : ℝ) := γ*(t-omega0^2*t^3/3)

theorem polynomial_d (t : ℝ) : HasDerivAt polynomial (γ*(1-(omega0*t)^2)) t := by
  have j := hasDerivAt_id' t
  apply ((j.sub (((j.pow 3).const_mul (omega0^2)).div_const 3)).const_mul γ).congr_deriv
  ring

theorem polynomial_total : polynomial halfTime-polynomial (-halfTime)=minEnergy := by
  have p := omega0_pos
  have k : omega0*halfTime=1 := mul_div_cancel₀ _ p.ne'
  rw [polynomial,polynomial,minEnergy,←cross_duration]
  linear_combination -(2/3)*γ*halfTime*(omega0*halfTime+1)*k

theorem Trace.mass_lower {Y W : ℝ → ℂ} (a : Trace Y W) :
    minEnergy≤mass W halfTime-mass W (-halfTime) := by
  have i (t : ℝ) := (a.mass_d t).sub (polynomial_d t)
  have m : Monotone (mass W-polynomial) := by
    apply monotone_of_deriv_nonneg (fun t => (i t).differentiableAt)
    intro t
    rw [(i t).deriv,sub_nonneg]
    exact mul_le_mul_of_nonneg_left (a.envelope t) γ_pos.le
  have w := m (show -halfTime≤halfTime by linarith [half_pos])
  simp only [Pi.sub_apply] at w
  linarith [polynomial_total]

theorem lower_energy {b : ℝ} (hb : b<minEnergy) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → b<p.energy := by
  apply by_large_sequence
  intro p h k
  obtain ⟨φ,i,Y,W,a⟩ := Profile.compact h
  obtain ⟨R,r⟩ := lower_length (show halfTime-(-halfTime)<minLength by
    unfold minLength;linarith [D_pos])
  have m := ((h.comp i.tendsto_atTop).eventually (eventually_ge_atTop R)).mono
    fun n j => (r (p (φ n)) j).le
  have e := Profile.arc_energy a m (fun n => le_of_not_gt (k (φ n)))
  exact hb.not_ge ((Profile.trace a).mass_lower.trans e)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.mass_lower
#print axioms ClosedSimilarity.Limits.lower_energy

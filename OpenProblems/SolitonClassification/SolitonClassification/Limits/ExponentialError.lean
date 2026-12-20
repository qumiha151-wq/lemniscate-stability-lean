import SolitonClassification.Limits.FluxEnvelope

/-! # Exponential suppression of the full perturbation including the stress-square factor -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

theorem absorb_square {c H : ℝ} (i : 0<c) (j : 0<H) :
    H^2*Real.exp (-c*H)≤(8/c^2)*Real.exp (-(c/2)*H) := by
  have e : H^2≤8/c^2*Real.exp (c/2*H) := by
    have f := Real.pow_div_factorial_le_exp (c/2*H) (by positivity) 2
    norm_num [Nat.factorial] at f
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [f]
  apply (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le).trans
  rw [mul_assoc,←Real.exp_add,show c/2*H+ -c*H= -(c/2)*H by ring]

theorem extra_exp {δ : ℝ} (d : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (p : Exponential.Circuit) (g : p.slow.Chart),
      δ≤p.minimumStress → 1≤p.H → ∀ t, ‖extra g t‖≤C*Real.exp (-c*p.H) := by
  obtain ⟨K,k,f⟩ := growth d
  obtain ⟨c,C,i,j,v⟩ := circuit_exponential_pitch d
  refine ⟨c/2,K*C*(8/c^2),by positivity,by positivity,fun p g a h t => ?_⟩
  have l := (f p g a h t).trans
    (mul_le_mul_of_nonneg_left (v p a).2 (by positivity))
  apply l.trans
  rw [show K*p.H^2*(C*Real.exp (-c*p.H))=K*C*(p.H^2*Real.exp (-c*p.H)) by ring,
    mul_assoc (K*C)]
  exact mul_le_mul_of_nonneg_left (absorb_square i p.Hp) (by positivity)

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.absorb_square
#print axioms ClosedSimilarity.Limits.Selected.Physical.extra_exp

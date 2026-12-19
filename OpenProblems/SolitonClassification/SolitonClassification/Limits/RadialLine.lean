import SolitonClassification.Limits.NoForce

/-! # The square of the tangent has a unique local limit away from the center -/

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

theorem normal_vector (h : ∀ᶠ y in 𝓝 x, W y=0) :
    Tendsto (fun q => ((p q.1).slow.F q.2:ℂ)*Complex.I*(p q.1).slow.T q.2)
      (focus x) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_mul,Complex.norm_I,Motion.unit,mul_one]
  simpa only [Complex.ofReal_zero,norm_zero] using (a.no_force h).ofReal.norm

theorem tangent_line (h : ∀ᶠ y in 𝓝 x, W y=0) (g : 0<‖Y x‖) :
    Tendsto (fun q => (p q.1).slow.T q.2 ^ 2)
      (focus x) (𝓝 (axis Y x ^ 2)) := by
  let Z (q : ℕ × ℝ) := (p q.1).slow.D*(p q.1).slow.Y q.2
  have t : Tendsto Z (focus x) (𝓝 (Y x)) := by
    simpa only [one_mul,Z,focus,Function.comp_apply] using ((a.gen.comp (tendsto_fst (g:=𝓝 x))).mul (a.pos x))
  have j : conj (Y x) ≠ 0 := by simpa using norm_pos_iff.mp g
  have c : Tendsto (fun q => conj (Z q)) (focus x) (𝓝 (conj (Y x))) :=
    (Complex.continuous_conj.tendsto _).comp t
  have b := ((((a.normal_vector h).mul_const 2).add t).div c j)
  have i : Y x/conj (Y x)=axis Y x^2 := by
    rw [axis,div_pow,←Complex.mul_conj',sq (Y x)]
    exact (mul_div_mul_left _ _ (norm_pos_iff.mp g)).symm
  rw [zero_mul,zero_add,i] at b
  apply b.congr'
  filter_upwards [c.eventually_ne j] with q q0
  simp only [Pi.div_apply]
  rw [(p q.1).slow.project,div_mul_cancel₀ _ (two_ne_zero : (2:ℂ)≠0)]
  change ((p q.1).slow.T q.2^2*conj (Z q)-Z q+Z q)/conj (Z q)=_
  rw [sub_add_cancel,mul_div_cancel_right₀ _ q0]

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.normal_vector
#print axioms ClosedSimilarity.Limits.Convergence.tangent_line

import SolitonClassification.Gap.UniformRemainder

/-! # Uniform smallness of the local expansion parameter even at the stress minimum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

theorem complex_zero {f : ℕ → ℂ} {g : ℕ → ℝ} (h : Tendsto g atTop (𝓝 0))
    (v : ∀ n, ‖f n‖≤g n) : Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) v h)

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem small (t : ℕ → ℝ) : Tendsto (fun n => (s n).gain (t n)*(s n).height (t n))
    atTop (𝓝 0) := by
  have h := a.cap.div_const budget
  rw [zero_div] at h
  apply squeeze_zero (fun n => (mul_pos ((s n).gain_pos _) ((s n).hp _)).le) _ h
  intro n
  rw [le_div_iff₀ budget_pos,mul_comm]
  exact (s n).err_le _

theorem factor : Tendsto (fun n => (s n).p.D) atTop (𝓝 1) := by
  have h : Tendsto (fun n => (s n).p.a) atTop (𝓝 1) :=
    tends_by_sub (tends_zero a.step.small fun n => Physical.defect _) tendsto_const_nhds
  have v : Tendsto (fun n => (s n).p.b) atTop (𝓝 0) := tends_zero a.step.small fun n => le_rfl
  have k := h.ofReal.add (v.ofReal.mul_const Complex.I)
  rw [Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_one] at k
  exact k

theorem suppress {F : Support → ℝ → ℂ} {m : ℕ} (v : RegularSize m F) (p : m≠0) (t : ℕ → ℝ) :
    Tendsto (fun n => ((s n).gain (t n):ℂ)^m*F (s n) (t n)) atTop (𝓝 0) := by
  obtain ⟨C,i,b⟩ := v.limited
  have l := ((a.small t).pow m).const_mul C
  rw [zero_pow p,mul_zero] at l
  apply complex_zero l
  intro n
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ((s n).gain_pos _),
    mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b _ _) (pow_pos ((s n).gain_pos _) _).le

end Regime

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.suppress
#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.factor

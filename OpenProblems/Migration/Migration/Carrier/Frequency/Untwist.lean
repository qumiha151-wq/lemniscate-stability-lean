import Migration.Carrier.Frequency.OrthoMatrix

/-! # Periodic representatives of Floquet functions and their original coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}

def demod (ξ : ℝ) (f : ℝ → ℂ) (x : ℝ) := conj (tone ξ x) * f x

theorem demod_cont (ξ : ℝ) (c : Continuous f) : Continuous (demod ξ f) := by
  have h : Continuous (tone ξ) :=
    continuous_iff_continuousAt.mpr fun x => (tone_deriv ξ x).continuousAt
  exact h.star.mul c

theorem Twisted.demod_cyclic (p : Twisted ξ f) : Cyclic (demod ξ f) := by
  intro x
  simp only [demod,tone_shift,p x,map_mul]
  rw [mul_comm (phase ξ) (f x),mul_mul_mul_comm,show conj (tone ξ (2*π)) * phase ξ = 1 from phase_unit ξ,mul_one]

theorem mode_split (ξ : ℝ) (n : ℤ) (x : ℝ) :
    mode ξ n x = mode 0 n x * tone ξ x := by
  simp only [mode,add_zero,tone_add]

theorem cf_demod (ξ : ℝ) (f : ℝ → ℂ) : cf 0 (demod ξ f) = cf ξ f := by
  funext n
  unfold cf
  apply congrArg avg
  funext x
  rw [demod,mode_split ξ n,map_mul,mul_assoc]

theorem remod (ξ : ℝ) (f : ℝ → ℂ) (x : ℝ) : demod ξ f x * tone ξ x = f x := by
  rw [demod,mul_comm _ (f x),mul_assoc,tone_conj,← tone_add,neg_add_cancel,tone_zero,mul_one]

theorem twisted_series (q : Twisted ξ f) (c : Continuous f) (s : Summable (cf ξ f))
    (x : ℝ) : HasSum (fun n => cf ξ f n * mode ξ n x) (f x) := by
  rw [← cf_demod] at s
  have a := (synthesize q.demod_cyclic (demod_cont ξ c) s x).mul_right (tone ξ x)
  simpa only [cf_demod,remod,mul_assoc,← mode_split] using a

theorem CellEigen.cont {u v : ℝ → ℂ} (e : CellEigen u v ξ μ f) : Continuous f := by
  obtain ⟨a,_,_,_,_,h,_⟩ := e.equation
  exact cont_der h.d0

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.cf_demod
#print axioms MigrationGeometry.Carrier.Frequency.twisted_series

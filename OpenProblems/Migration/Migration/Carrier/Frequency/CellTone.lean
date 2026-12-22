import Migration.Carrier.Frequency.MatrixBound

/-! # Exponential modes on one cell and their quasiperiodic boundary values -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {n l : ℤ} {f g h : ℝ → ℂ}

def tone (r x : ℝ) := Complex.exp (((r*x:ℝ):ℂ) * Complex.I)
def mode (ξ : ℝ) (n : ℤ) := tone (n+ξ)
def phase (ξ : ℝ) := tone ξ (2*π)

theorem tone_norm (r x : ℝ) : ‖tone r x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem tone_conj (r x : ℝ) : conj (tone r x) = tone (-r) x := by
  simp [tone,← Complex.exp_conj]

theorem tone_add (r s x : ℝ) : tone (r+s) x = tone r x * tone s x := by
  simp only [tone,add_mul,Complex.ofReal_add,Complex.exp_add]

theorem tone_shift (r x y : ℝ) : tone r (x+y) = tone r x * tone r y := by
  simp only [tone,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem tone_cycle (n : ℤ) : tone n (2*π) = 1 := by
  unfold tone
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  ring

theorem tone_zero (x : ℝ) : tone 0 x = 1 := by simp [tone]

theorem tone_deriv (r x : ℝ) :
    HasDerivAt (tone r) ((r:ℂ)*Complex.I*tone r x) x := by
  convert (((hasDerivAt_id' x).const_mul r).ofReal_comp.mul_const Complex.I).cexp using 1
  · rfl
  · simp only [tone,mul_one]
    ring

theorem mode_deriv (ξ : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (mode ξ n) (symbol ξ n * Complex.I * mode ξ n x) x := tone_deriv _ _

theorem mode_cont (ξ : ℝ) (n : ℤ) : Continuous (mode ξ n) :=
  continuous_iff_continuousAt.mpr fun x => (mode_deriv ξ n x).continuousAt

theorem mode_norm (ξ : ℝ) (n : ℤ) (x : ℝ) : ‖mode ξ n x‖ = 1 := tone_norm _ _

theorem mode_cycle (ξ : ℝ) (n : ℤ) : mode ξ n (2*π) = phase ξ := by
  simp only [mode,tone_add,tone_cycle,one_mul,phase]

theorem phase_unit (ξ : ℝ) : conj (phase ξ)*phase ξ = 1 := by
  rw [phase,tone_conj,← tone_add,neg_add_cancel,tone_zero]

theorem mode_shift (ξ : ℝ) (n l : ℤ) (x : ℝ) :
    conj (mode ξ n x)*mode 0 l x = conj (mode ξ (n-l) x) := by
  simp only [mode,tone_conj,← tone_add,Int.cast_sub]
  congr 1
  ring

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.mode_deriv
#print axioms MigrationGeometry.Carrier.Frequency.mode_shift
#print axioms MigrationGeometry.Carrier.Frequency.phase_unit

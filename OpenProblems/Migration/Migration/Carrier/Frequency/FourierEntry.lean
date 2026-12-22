import Migration.Carrier.Frequency.TwoWay
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # A common rapid majorant for a second-order divergence term and a potential -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {ξ μ : ℝ} {U V z : ℤ → ℂ} {n l : ℤ}

def Fast (U : ℤ → ℂ) := Rapid (fun l => ‖U l‖)
def major (U V : ℤ → ℂ) (l : ℤ) := ‖U l‖ + wt l * ‖V l‖

theorem major_rapid (u : Fast U) (v : Fast V) : Rapid (major U V) := by
  refine ⟨fun l => add_nonneg (norm_nonneg _) (mul_nonneg (wt_pos _).le (norm_nonneg _)),?_⟩
  intro k
  convert (u.summable k).add (v.summable (k+1)) using 1
  funext l
  simp only [major,pow_succ]
  ring

def symbol (ξ : ℝ) (n : ℤ) : ℂ := ((n:ℝ)+ξ:ℝ)
def entry (U V : ℤ → ℂ) (ξ : ℝ) (n l : ℤ) :=
  U l - symbol ξ n * symbol ξ (n-l) * V l

theorem symbol_norm (ξ : ℝ) (n : ℤ) : ‖symbol ξ n‖ = freq ξ n :=
  Complex.norm_real _

theorem freq_shift (ξ : ℝ) (n l : ℤ) : freq ξ (n-l) ≤ (1+freq ξ n) * wt l := by
  have d := (le_abs_self _).trans (freq_dist ξ n (n-l))
  rw [sub_right_comm,sub_self,zero_sub,Int.cast_neg,abs_neg] at d
  unfold wt
  nlinarith only [d,mul_nonneg (freq_nn ξ n) (abs_nonneg (l:ℝ))]

theorem entry_bound (U V : ℤ → ℂ) (ξ : ℝ) (n l : ℤ) :
    ‖entry U V ξ n l‖ ≤ (1+freq ξ n)^2 * major U V l := by
  have f := freq_nn ξ n
  have t := wt_pos l
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,symbol_norm,symbol_norm,major,mul_add]
  apply add_le_add
  · exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith))
  · rw [sq,mul_assoc (1+freq ξ n),← mul_assoc (1+freq ξ n) (wt l),← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (freq_shift ξ n l) (freq_nn _ _) (by linarith)) (norm_nonneg _)

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.major_rapid
#print axioms MigrationGeometry.Carrier.Frequency.entry_bound

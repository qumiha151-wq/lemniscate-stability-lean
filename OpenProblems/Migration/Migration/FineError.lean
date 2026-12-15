import Migration.FineFactorial
import Migration.FineSymbol

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
open PhysicalModes GeometricRate Support
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open AngleRecovery.Parametric ProjectedAngle

def proxy (x : ℝ) := trunc 128 (wave x) * trunc 8 (-(alpha*Real.sin x))

theorem trunc_bound {n : ℕ} {r t : ℝ} (hr : |r| ≤ t)
    (hn : 2*t ≤ n+1) :
    ‖direction r - trunc n r‖ ≤ t^n / (n.factorial:ℝ) * 2 := by
  let z := (r:ℂ)*Complex.I
  have hv : ‖z‖ ≤ t := by simpa [z] using hr
  have h := Complex.exp_bound' (x:=z) (n:=n) (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),Nat.cast_succ]; linarith only [hn,hv])
  have u := pow_le_pow_left₀ (norm_nonneg _) hv n
  apply h.trans
  have p : (0:ℝ) < n.factorial := by positivity
  apply (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right u p.le)
    (by norm_num : (0:ℝ) ≤ 2))
  ring

theorem close_proxy (x : ℝ) :
    ‖seedDir wave alpha x - proxy x‖ ≤ 1/2^212 := by
  let t := -(alpha*Real.sin x)
  have s : |t| ≤ 1/2^25 := by
    rw [show t=-(alpha*Real.sin x) from rfl,abs_neg,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans alpha_small
  have a : ‖direction (wave x)-trunc 128 (wave x)‖ ≤ 1/2^256 := by
    apply (trunc_bound (wave_abs x) (by norm_num : 2*(12:ℝ) ≤ (128:ℕ)+1)).trans
    norm_num [Nat.factorial]
  have b : ‖direction t - trunc 8 t‖ ≤ 1/2^214 := by
    apply (trunc_bound s (by norm_num : 2*(1/2^25:ℝ) ≤ (8:ℕ)+1)).trans
    norm_num [Nat.factorial]
  have c : ‖trunc 128 (wave x)‖ ≤ 2 := by
    have y := norm_sub_norm_le (trunc 128 (wave x)) (direction (wave x))
    rw [unit_direction,norm_sub_rev] at y
    linarith only [a,y]
  have e : seedDir wave alpha x = direction (wave x)*direction t := by
    rw [seedDir,perturb,sub_eq_add_neg,direction,direction,direction,Complex.ofReal_add,
      add_mul,Complex.exp_add]
  rw [e,proxy]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (trunc 128 (wave x)*direction t) _).trans
  rw [←sub_mul,←mul_sub,norm_mul,norm_mul,unit_direction,mul_one]
  exact (add_le_add a (mul_le_mul c b (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem proxy_cont : Continuous proxy := by
  have w := wave_smooth.continuous
  unfold proxy trunc
  fun_prop

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.close_proxy
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fine.proxy_cont

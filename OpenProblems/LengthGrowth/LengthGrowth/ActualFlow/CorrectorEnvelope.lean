import LengthGrowth.ActualFlow.CorrectorScale
import LengthGrowth.ActualFlow.CorrectorSize
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Corrector
set_option maxHeartbeats 800000

def cosinePart (χ : ℝ → ℝ) (x : ℝ) := χ x - (1/2)*deriv (deriv χ) x
def sinePart (χ : ℝ → ℝ) (x : ℝ) := (3/2)*deriv χ x

variable {χ ζ : ℝ → ℝ} {M q : ℝ}

theorem smooth_nat (h : ContDiff ℝ ∞ χ) (n : ℕ) : ContDiff ℝ n χ :=
  h.of_le (by exact_mod_cast (le_top (a := (n:ENat))))

theorem parts (h : ContDiff ℝ ∞ χ) :
    ContDiff ℝ 4 (cosinePart χ) ∧ ContDiff ℝ 4 (sinePart χ) ∧
    mode χ = wave (cosinePart χ) (sinePart χ) := by
  have hs : ContDiff ℝ 6 χ := smooth_nat h 6
  have hp : ContDiff ℝ 5 (deriv χ) := hs.deriv'
  have hq : ContDiff ℝ 4 (deriv (deriv χ)) := hp.deriv'
  have hf : ContDiff ℝ 4 χ := smooth_nat h 4
  have hg : ContDiff ℝ 4 (deriv χ) := hp.of_le (by norm_num)
  refine ⟨?_,?_,funext (mode_eq (smooth_nat h 2))⟩
  · unfold cosinePart
    fun_prop
  · unfold sinePart
    fun_prop

theorem part_jets (h : ContDiff ℝ ∞ χ) (n : ℕ) (hn : n ≤ 4) (y : ℝ) :
    iteratedDeriv n (cosinePart χ) y =
      iteratedDeriv n χ y - 1/2 * iteratedDeriv (n+2) χ y ∧
    iteratedDeriv n (sinePart χ) y = 3/2 * iteratedDeriv (n+1) χ y := by
  have hp : ContDiff ℝ 5 (deriv χ) := (show ContDiff ℝ 6 χ from smooth_nat h 6).deriv'
  have hq : ContDiff ℝ 4 (deriv (deriv χ)) := hp.deriv'
  have ht : ContDiff ℝ n (fun x => 1/2 * deriv (deriv χ) x) :=
    contDiff_const.mul (hq.of_le (by exact_mod_cast hn))
  constructor
  · unfold cosinePart
    rw [iteratedDeriv_fun_sub (smooth_nat h n).contDiffAt ht.contDiffAt,
      iteratedDeriv_const_mul_field,iteratedDeriv_succ',iteratedDeriv_succ']
  · unfold sinePart
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_succ']

theorem part_bounds (hζ : ContDiff ℝ ∞ ζ)
    (hb : ∀ n : ℕ, n ≤ 6 → ∀ y : ℝ, |iteratedDeriv n ζ y| ≤ M)
    (hp : 0 < q) (hq : q ≤ 1) (y : ℝ) (j n : ℕ) (hj : j ≤ n) (hn : n ≤ 4) :
    |iteratedDeriv n (cosinePart (window ζ q)) y| ≤ 3*q*(q^j*M) ∧
    |iteratedDeriv n (sinePart (window ζ q)) y| ≤ 3*q*(q^j*M) := by
  obtain ⟨ea,eb⟩ := part_jets (window_smooth hζ q) n hn y
  rw [ea,eb]
  have a := abs_le.mp (window_bound hζ hb hp hq y hj (by omega))
  have b := abs_le.mp (window_bound hζ hb hp hq y (n:=n+1) (j:=j) (by omega) (by omega))
  have c := abs_le.mp (window_bound hζ hb hp hq y (n:=n+2) (j:=j) (by omega) (by omega))
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [a,b,c]

theorem mode_estimates (hζ : ContDiff ℝ ∞ ζ)
    (hb : ∀ n : ℕ, n ≤ 6 → ∀ y : ℝ, |iteratedDeriv n ζ y| ≤ M)
    (hp : 0 < q) (hq : q ≤ 1) (y : ℝ) :
    (∀ n : ℕ, n ≤ 4 → |iteratedDeriv n (mode (window ζ q)) y| ≤ 96*M*q) ∧
      |residual (mode (window ζ q)) y| ≤ 57*M*q^2 := by
  obtain ⟨ha,hb',e⟩ := parts (window_smooth hζ q)
  have h := part_bounds hζ hb hp hq y
  rw [e]
  constructor
  · intro n hn
    exact (wave_size ha hb' (fun i hi => (h 0 i (Nat.zero_le _) hi).1)
      (fun i hi => (h 0 i (Nat.zero_le _) hi).2) n hn).trans_eq (by ring)
  · exact (wave_residual_bound ha hb' (fun i he hi => (h 1 i he hi).1)
      (fun i he hi => (h 1 i he hi).2)).trans_eq (by ring)

end LengthGrowth.RotatingFront.Corrector

#print axioms LengthGrowth.RotatingFront.Corrector.mode_estimates

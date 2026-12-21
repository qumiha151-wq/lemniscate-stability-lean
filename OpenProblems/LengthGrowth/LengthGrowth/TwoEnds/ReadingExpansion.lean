import LengthGrowth.TwoEnds.ReadingInputs

/-! # Exact Taylor formula and a quadratic Lipschitz remainder on the L² space -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

def read (R : ℝ) (k : ℝ → ℝ) (u : H) : Targets := readings R (k + re u)

def rem (R : ℝ) (k : ℝ → ℝ) (u : H) : Targets := (0,Join.remainder R k (re u))

def value (R : ℝ) (k : ℝ → ℝ) (u : H) := observables R (weight R k) (re u)

theorem rem_norm (R : ℝ) (k : ℝ → ℝ) (u : H) :
    ‖rem R k u‖ = |Join.remainder R k (re u)| := by
  rw [rem,Prod.norm_def]
  simp

theorem expand (hl : 1 ≤ R) (hk : Continuous k) (u : H) :
    read R k u = readings R k + value R k u + rem R k u := by
  have p := re_int (zero_le_one.trans hl) u
  exact Prod.ext (by simp [read,readings,bend,rem,value,observables,
    intervalIntegral.integral_add (hk.intervalIntegrable 0 R) p])
    (expand_position hl hk p)

theorem quadratic (hl : 1 ≤ R) (hk : Continuous k) (u : H) :
    ‖rem R k u‖ ≤ R^2 * ‖u‖^2 := by
  have b := zero_le_one.trans hl
  rw [rem_norm]
  refine (remainder_sq hl hk (re_int b u)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_pos b _) (re_mass b u) 2) b).trans_eq ?_)
  rw [mul_pow,sq_sqrt b]
  ring

theorem variation (hl : 1 ≤ R) (hk : Continuous k) (u v : H) :
    ‖rem R k u - rem R k v‖ ≤ R^2 * (‖u‖ + ‖v‖) * ‖u-v‖ := by
  have b := zero_le_one.trans hl
  have p := remainder_diff hl hk (re_int b u) (re_int b v)
  have e : ‖rem R k u - rem R k v‖ =
      |Join.remainder R k (re u) - Join.remainder R k (re v)| := by
    simp [rem,Prod.norm_def]
  rw [e]
  have j := add_le_add (re_mass b u) (re_mass b v)
  rw [← mul_add] at j
  refine p.trans ((mul_le_mul (mul_le_mul_of_nonneg_left j b) (re_diff b u v)
    (mass_pos b _) (by positivity)).trans_eq ?_)
  rw [show R * (sqrt R * (‖u‖ + ‖v‖)) * (sqrt R * ‖u-v‖) =
    R * (sqrt R)^2 * (‖u‖ + ‖v‖) * ‖u-v‖ by ring,sq_sqrt b,sq]

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.expand
#print axioms LengthGrowth.TwoEnds.Closing.quadratic
#print axioms LengthGrowth.TwoEnds.Closing.variation

import SolitonClassification.Limits.SpatialBound

/-! # Emergence of pure dilation for actual families -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius
namespace Profile
variable (p : Profile)


theorem size_measure :
    p.H^2 ≤ Decay.measureAt p.c p.a p.b 0 0 p.o p.o := by
  unfold Decay.measureAt
  refine (le_div_self (sq_nonneg _) p.ap p.a_le).trans ?_
  exact le_add_of_nonneg_right (mul_nonneg p.ap.le (sq_nonneg _))

theorem dist_bound : ‖p.D-1‖ ≤ 2*(|p.b|/p.a) := by
  rw [D,add_sub_right_comm]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr p.a_le)]
  have g := le_div_self (abs_nonneg p.b) p.ap p.a_le
  linarith [p.lower_a]

theorem pure {p : ℕ → Profile} (h : Tendsto (fun n => (p n).H) atTop atTop) :
    Tendsto (fun n => (p n).D) atTop (𝓝 1) := by
  have e := Decay.escape (fun n => (p n).c) (fun n => (p n).a) (fun n => (p n).b)
    (fun _ => 0) (fun _ => 0) (fun n => (p n).o) (fun n => (p n).o)
    (fun n => (p n).law') (fun n => (p n).varies)
    (tendsto_atTop_mono (fun n => (p n).size_measure) ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp h))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have w := e.const_mul 2
  rw [mul_zero] at w
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (p n).dist_bound) w

theorem compact {p : ℕ → Profile} (h : Tendsto (fun n => (p n).H) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y W,
      Convergence (fun n => (p (φ n)).slow) Y W := by
  have e : Tendsto (fun n => (p n).slow.h) atTop atTop :=
    h.congr (fun n => (p n).A_sq.symm)
  exact subsequence universal_large (fun n => (p n).sized) e (pure h)

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Profile.pure
#print axioms ClosedSimilarity.Limits.Profile.compact

import SolitonClassification.Gap.ReturnQuotient

/-! # A nonzero relative multiplier excludes every bounded half-turn resonance -/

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

theorem spin_half {x : ℝ} (j : ℤ) (h : x=j*π) : spin (2*x)=1 :=
  spin_integral.mpr ⟨j,by rw [h];ring⟩

theorem positive_slope : (slopeGap:ℂ)*Complex.I≠0 :=
  mul_ne_zero (by exact_mod_cast slopeGap_pos.ne') Complex.I_ne_zero

open Exponential
namespace Intermediate
variable {p : ℕ → Circuit} {l : ℕ → ℝ} (i : Intermediate p)
include i

theorem no_return (j : ∀ n, (p n).SupportLap (l n)) (c : ∃ B, ∀ n, |Physical.turn (p n) (l n)|≤B) :
    ∀ᶠ n in atTop, ¬∃ m : ℤ, Physical.turn (p n) (l n)=m*π := by
  filter_upwards [(i.drift_law j c).eventually_ne positive_slope] with n h
  rintro ⟨m,u⟩
  apply h
  rw [jump,spin_half m u,sub_self,zero_div]

end Intermediate

theorem product_sequence {p : ℕ → Circuit}
    (v : ∀ n, (p n).minimumStress<1/((n:ℝ)+1))
    (w : ∀ n : ℕ, (n:ℝ)+1<product (p n)) : Intermediate p := by
  have h (n : ℕ) := lt_trans (by positivity : (0:ℝ)<n+1) (w n)
  have j : Tendsto (fun n => product (p n)) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ)≤product (p n) by linarith only [w n])
      tendsto_natCast_atTop_atTop
  have d : Tendsto (fun n => (p n).minimumStress) atTop (𝓝 0) :=
    squeeze_zero (fun n => (floor_range _).1) (fun n => (v n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨fun n => product_pos (h n),by simpa only [floor,sqrt_zero] using d.sqrt,separation_limit h j⟩

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Intermediate.no_return
#print axioms ClosedSimilarity.Limits.Selected.Gap.product_sequence

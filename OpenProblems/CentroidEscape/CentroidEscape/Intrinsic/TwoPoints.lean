import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A geometric lower bound for the mean projection from only two points. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace CentroidEscape.Intrinsic
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open MeasureTheory

theorem unit_chord {x u : ℝ → ℝ} (dx : ∀ s, HasDerivAt x (u s) s)
    (du : ∀ s, |u s| ≤ 1) {a b : ℝ} (hab : a ≤ b) : |x b - x a| ≤ b-a := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := 1)
    (fun t (_ : t ∈ Icc a b) => (dx t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs]; exact du t) b (right_mem_Icc.mpr hab)
  simpa only [Real.norm_eq_abs,one_mul] using h

variable {x : ℝ → ℝ}

theorem from_left (hx : Continuous x) (hl : ∀ a b, a ≤ b → |x b - x a| ≤ b-a)
    {a b : ℝ} (hab : a ≤ b) :
    (b-a)*x a - (b-a)^2/2 ≤ ∫ t in a..b, x t := by
  calc
    _ = ∫ t in a..b, (x a+a)-t := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
        ((show Continuous (fun z : ℝ => z) from continuous_id).intervalIntegrable ..),intervalIntegral.integral_const,
        smul_eq_mul,integral_id]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hab
      ((continuous_const.sub continuous_id).intervalIntegrable ..)
      (hx.intervalIntegrable ..) fun t ht => by
        linarith only [(abs_le.mp (hl a t ht.1)).1]

theorem from_right (hx : Continuous x) (hl : ∀ a b, a ≤ b → |x b - x a| ≤ b-a)
    {a b : ℝ} (hab : a ≤ b) :
    (b-a)*x b - (b-a)^2/2 ≤ ∫ t in a..b, x t := by
  calc
    _ = ∫ t in a..b, (x b-b)+t := by
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable ..)
        ((show Continuous (fun z : ℝ => z) from continuous_id).intervalIntegrable ..),intervalIntegral.integral_const,
        smul_eq_mul,integral_id]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on hab
      ((continuous_const.add continuous_id).intervalIntegrable ..)
      (hx.intervalIntegrable ..) fun t ht => by
        linarith only [(abs_le.mp (hl t b ht.2)).2]

/-- Sharp lower bound between two observations. The two extremal lines
meet a distance (b-a+x(a)-x(b))/2 to the right of a. -/
theorem two_anchors (hx : Continuous x) (hl : ∀ a b, a ≤ b → |x b - x a| ≤ b-a)
    {a b : ℝ} (hab : a ≤ b) :
    (b-a)*(x a+x b)/2 - (b-a)^2/4 + (x a-x b)^2/4 ≤ ∫ t in a..b, x t := by
  let c := (a+b+x a-x b)/2
  obtain ⟨l,h⟩ := abs_le.mp (hl a b hab)
  have ac : a ≤ c := by unfold c; linarith only [h]
  have cb : c ≤ b := by unfold c; linarith only [l]
  have e := add_le_add (from_left hx hl ac) (from_right hx hl cb)
  rw [intervalIntegral.integral_add_adjacent_intervals (hx.intervalIntegrable ..)
    (hx.intervalIntegrable ..)] at e
  apply le_trans _ e
  unfold c
  exact le_of_eq (by ring)

end

section

/-- Any projection with speed at most one is covered. The sample location
and the pointwise lower bounds may be chosen independently of the flow. -/
theorem lower_mean {x : ℝ → ℝ} (hx : Continuous x) (hl : ∀ a b, a ≤ b → |x b - x a| ≤ b-a)
    {L h m : ℝ} (hh : h ∈ Icc 0 L) (ha : m ≤ x 0) (hb : m ≤ x h) :
    L*m - h^2/4 - (L-h)^2/2 ≤ ∫ t in (0:ℝ)..L, x t := by
  have e := add_le_add (two_anchors hx hl hh.1) (from_left hx hl hh.2)
  rw [intervalIntegral.integral_add_adjacent_intervals (hx.intervalIntegrable ..)
    (hx.intervalIntegrable ..)] at e
  linarith only [e,sq_nonneg (x 0-x h),
    mul_le_mul_of_nonneg_left (add_le_add ha hb) hh.1,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hh.2)]

theorem two_point_test {x u : ℝ → ℝ} {L : ℝ}
    (dx : ∀ s, HasDerivAt x (u s) s) (du : ∀ s, |u s| ≤ 1)
    (hL : 0 < L) (hT : L ≤ 15/2)
    (ha : 27/20 ≤ x 0) (hb : 27/20 ≤ x (35*L/64)) :
    1/60 < (∫ t in (0:ℝ)..L, x t)/L := by
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun s => (dx s).continuousAt
  apply (lt_div_iff₀ hL).mpr
  apply lt_of_lt_of_le _ (lower_mean hx (fun _ _ h => unit_chord dx du h)
    (show 35*L/64 ∈ Icc 0 L from ⟨by positivity,by linarith only [hL]⟩) ha hb)
  linarith only [hL,mul_le_mul_of_nonneg_left hT hL.le]

end

end CentroidEscape.Intrinsic

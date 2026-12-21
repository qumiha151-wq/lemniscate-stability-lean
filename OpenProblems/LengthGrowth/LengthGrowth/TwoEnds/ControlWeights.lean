import LengthGrowth.TwoEnds.ControlIntegral

/-! # Comparing the size of a displacement with the decaying curvature scale -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


open Chart
namespace Gauge

variable {F G : Surface a η C} {U V : Budget a η C}

namespace Strip
variable (S : Strip a η C)

theorem amp_pos (t : ℝ) : 0 < amp S t := mul_pos (sqrt_pos.mpr S.pos) (radius_pos _)
theorem small_pos (t : ℝ) : 0 < Gauge.small S t := mul_pos (S.amp_pos t) (exp_pos _)
theorem decays (ht : 0 ≤ t) : Gauge.small S t ≤ amp S t :=
  mul_le_of_le_one_right (S.amp_pos t).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr S.weight.le) ht))

theorem square_le (ht : 0 ≤ t) : square S t ≤ mixed S t :=
  mul_le_mul_of_nonneg_right (S.decays ht) (S.small_pos t).le

theorem mixed_le (t : ℝ) : mixed S t ≤ Gauge.small S t :=
  mul_le_of_le_one_left (S.small_pos t).le S.small

end Strip

theorem across_mono (h : ∀ S t, 0 ≤ t → U S t ≤ V S t) :
    ∀ S t, 0 ≤ t → across U S t ≤ across V S t :=
  fun S t ht => mul_le_mul_of_nonneg_left (h S t ht) (zero_le_one.trans (S.length t))

namespace Control

theorem bounded (h : Control amp F) : Control one F := h.grow fun S _ _ => S.small
theorem damping (h : Control small F) : Control amp F := h.grow fun S _ => S.decays
theorem weaker (h : Control square F) : Control mixed F := h.grow fun S _ => S.square_le
theorem drop (h : Control mixed F) : Control small F := h.grow fun S t _ => S.mixed_le t
theorem keep (h : Control (across square) F) : Control (across mixed) F :=
  h.grow (across_mono fun S _ => S.square_le)
theorem firstOrder (h : Control (across mixed) F) : Control (across small) F :=
  h.grow (across_mono fun S t _ => S.mixed_le t)

theorem independent (f : Strip a η C → ℝ → ℝ → ℝ)
    (hc : ∀ S, Continuous (Function.uncurry (f S)))
    (b : 0 < B) (e : ∀ S t, 0 ≤ t → ∀ s ∈ Icc 0 (S.len t), |f S t s| ≤ B) :
    Control one (fun S _ => f S) :=
  ⟨fun S _ _ => hc S,B,b,fun S x y _ _ t ht s hs =>
    Pair.const (S.nonneg x y) ((e S t ht s hs).trans_eq (mul_one B).symm)⟩

end Control
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.decays
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.keep
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Control.independent

import LengthGrowth.TwoEnds.AbsorbLength

/-! # The length speed and the transport coefficient as functions of the low rows -/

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

variable (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C)

include h k c

omit k c in
theorem static (η C : ℝ) :
    Control amp (fun (S : Strip a η C) _ t _ => staticRate a S.l t) := by
  obtain ⟨B,b,p⟩ := arm_cost h
  refine ⟨fun S _ _ => (static_rate_cont h S.initial).comp continuous_fst,
    B,b,fun S x y _ _ t _ _ _ => Pair.const (S.nonneg x y) ?_⟩
  have r := S.length t
  have e : damp (S.len t) ≤ radius S.R := by
    rw [damp,radius,Real.exp_le_exp]
    linarith [S.long,S.start.1,length_min S.speed.le S.l t,show S.len t = lengthAt S.l a.w t from rfl]
  have j : radius S.R ≤ amp S t := le_mul_of_one_le_left (radius_pos _).le
    (one_le_sqrt.mpr (by linarith [S.long]))
  change |staticRate a S.l t| ≤ B * amp S t
  rw [staticRate,abs_neg]
  exact (le_add_of_nonneg_left (sqrt_nonneg _)).trans
    ((p _ r).trans (mul_le_mul_of_nonneg_left (e.trans j) b.le))

theorem predicted :
    Control top (fun (S : Strip a η C) x t _ => S.P.predicted x t) :=
  (static h η C).long.sub ((changingRate h k c).absorb h k)

theorem transport :
    Control top (fun (S : Strip a η C) => S.P.transport) :=
  ((predicted h k c).right (tail a η C)).sub
    ((move a k c).long.right (cutTime a η C))

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.static
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.predicted
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.transport

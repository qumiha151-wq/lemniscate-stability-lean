import LengthGrowth.TwoEnds.CenterZero

/-! # Real weighted lifting of the continuous part of the curvature source -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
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

theorem center_reads (hx : S.In x) :
    Reads (S.P.centerLoad x) (S.P.extraWeighted x) := by
  have c : Continuous (Function.uncurry (S.P.extraWeighted x)) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_fst).rexp.mul (S.core_cont hx))
  have o (t s : ℝ) (hs : S.len t ≤ s) : S.P.extraWeighted x t s = 0 := by
    rw [Wing.extraWeighted,S.core_out x t s hs,mul_zero,Complex.ofReal_zero]
  obtain ⟨g,v,e⟩ := continuous_slices c S.len_cont o
  obtain ⟨A,_,p⟩ := core_difference S.front S.weight S.cost
  have r : ∀ᵐ t ∂half, ‖g t‖ ≤ (A * S.R^2 * radius S.R * ‖x‖) * fade η t := by
    filter_upwards [half_pos] with t ht
    have b := p S x 0 hx S.initial_zero t ht.le
    rw [sub_zero,S.zero_norm] at b
    rw [scaled_endNorm (e t) (L := S.len t) (fun s hs => by rw [S.core_out x t s hs,mul_zero])]
    exact b
  obtain ⟨f,j,_⟩ := fade_lift S.weight v.aestronglyMeasurable r
  have h : ∃ u, Reads u (S.P.extraWeighted x) := by
    refine ⟨f,?_⟩
    filter_upwards [j] with t k
    rw [k]
    exact e t
  rw [Wing.centerLoad,dif_pos h]
  exact h.choose_spec

theorem center_real (hx : S.In x) :
    Edge.realLoad (S.P.centerLoad x) = S.P.centerLoad x := by
  apply Edge.realLoad_eq
  filter_upwards [S.center_reads hx] with t ht
  apply half_real.mpr
  filter_upwards [ht] with s e
  rw [e,Wing.extraWeighted,Complex.ofReal_re]

theorem center_value (hx : S.In x) :
    Value S.len (S.P.centerLoad x) (fun t s => exp (η*t) * S.P.extra x t s) := by
  filter_upwards [S.center_reads hx] with t ht
  filter_upwards [ht] with s q _
  rw [q,Wing.extraWeighted,Complex.ofReal_re]

end Strip
end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.center_reads
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.center_real
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.center_value

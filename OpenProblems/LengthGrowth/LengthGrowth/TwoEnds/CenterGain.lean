import LengthGrowth.TwoEnds.CenterLift

/-! # Realization of the common Lipschitz constant on both weighted half-lines -/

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

variable (h : Matching.Front a) (k : 0 < η) (c : 1 ≤ C)

include h k c

omit h k c in
theorem Strip.center_distance (S : Strip a η C) (hx : S.In x) (hy : S.In y) :
    ∀ᵐ t ∂half, ‖(S.P.centerLoad x - S.P.centerLoad y) t‖ =
      exp (η*t) * endNorm (S.len t) (S.P.extra x t - S.P.extra y t) := by
  filter_upwards [S.center_reads hx,S.center_reads hy,Lp.coeFn_sub
    (S.P.centerLoad x) (S.P.centerLoad y)] with t u v e
  rw [e,Pi.sub_apply]
  apply scaled_endNorm
  · filter_upwards [u,v,Lp.coeFn_sub (S.P.centerLoad x t) (S.P.centerLoad y t)] with s i j e
    rw [e,Pi.sub_apply,i,j,Wing.extraWeighted,Wing.extraWeighted,Pi.sub_apply,
      mul_sub,Complex.ofReal_sub]
  · intro s hs
    rw [Pi.sub_apply,S.core_out x t s hs,S.core_out y t s hs,sub_zero,mul_zero]

theorem gain_center : Gain 2 (fun (S : Strip a η C) => S.P.centerLoad) := by
  obtain ⟨A,b,v⟩ := core_difference h k c
  refine ⟨fun S => S.P.center_zero,fun S _ hx => S.center_real hx,
    A*(sqrt η)⁻¹,by positivity,fun S x y hx hy => ?_⟩
  let p := S.P.centerLoad x - S.P.centerLoad y
  have e : ∀ᵐ t ∂half, ‖p t‖ ≤ (A*S.R^2*radius S.R*‖x-y‖)*fade η t := by
    filter_upwards [S.center_distance hx hy,half_pos] with t i ht
    exact i.le.trans (v S x y hx hy t ht.le)
  obtain ⟨q,r,f⟩ := fade_lift k (Lp.aestronglyMeasurable p) e
  have z : q = p := Lp.ext r
  rw [z] at f
  exact f.trans_eq (by ring)

end Gauge
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.center_distance
#print axioms LengthGrowth.TwoEnds.Motion.Gauge.gain_center

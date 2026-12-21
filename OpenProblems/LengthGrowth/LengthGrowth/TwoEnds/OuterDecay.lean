import LengthGrowth.TwoEnds.OuterSection

/-! # Integrable weighted trace and pointwise curvature at the left endpoint -/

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

open Chart Arc
namespace Wing
variable (P : Wing l a.w η C)
variable {V : Fin 5 → ℝ → ℝ}

theorem outer_integrable (w : 0 < η) (x : Sources) : Integrable (P.outerBound x) half := by
  have m : MemLp (fun t => exp (-η*t)) 2 half := by
    apply (fade_mem (show 0 < 2*η by positivity)).ae_eq
    filter_upwards [half_pos] with t ht
    rw [fade,max_eq_left ht.le,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  exact m.integrable_mul ((Lp.memLp ((P.space x).1 2)).norm.add
    (Lp.memLp ((P.space x).1 3)).norm)

end Wing
open Gauge
namespace System
variable (D : System a n R l m η C B)

theorem Evolution.outer_value (e : D.Evolution x) (b : Accurate R a.w η C) (ht : 0 ≤ t) :
    |(D.data x).V t 0 + 1| ≤ exp (-η*t)*(1/500) := by
  have h := D.left.length t
  have q := (e.readV D ht 1 zero_le_one).2
  rw [(e.outer D t).2.1,Pi.neg_apply,Wing.unitValue,Weak.flat,mul_one] at q
  change D.V x t 0 = -D.left.P.curvature x t (D.left.len t) at q
  erw [Wing.curvature,(Chart.flat a h (s := D.left.len t) (by linarith)).eq_of_nhds] at q
  change |D.V x t 0 + 1| ≤ _
  rw [q,neg_add_rev,add_assoc,neg_add_cancel,add_zero,abs_neg]
  exact D.left.low_small b e.coupled.fixed.1 ht (right_mem_Icc.mpr (zero_le_one.trans h)) 0

theorem Evolution.outer_second (e : D.Evolution x) :
    ∀ᵐ t ∂half, |(D.data x).jet 2 t 0| ≤ D.left.P.outerBound x t := by
  filter_upwards [half_pos,D.left.P.samples D.left.initial D.left.speed.le x,
    (D.left.P.domain x).spatial] with t ht j k
  obtain ⟨V,v⟩ := j
  rw [e.left_second D ht v,abs_neg]
  exact v.bound _ (D.left.length t) k

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Wing.outer_integrable
#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.outer_second

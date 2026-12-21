import LengthGrowth.TwoEnds.UniformTracking

/-! # A fixed disk containing the entire normalized arc for all times from one onward -/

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


open Gauge
namespace System
variable (D : System a n R l m η C B)


variable {z : ℝ}

open LengthGrowth.Winding
variable {r δ : ℝ}

theorem Evolution.point_mem (e : D.Evolution x) (t : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    D.point x t z ∈ Icc (-(D.span x t).2) (D.span x t).1 := by
  have k := (e.good D).positive t
  have a := mul_nonneg k.le hz.1
  have v := mul_le_of_le_one_right k.le hz.2
  rw [point,(D.frame_span x t).1]
  exact ⟨by linarith,by linarith [(D.frame_span x t).2]⟩

theorem Evolution.arc_disk (e : D.Evolution x) (b : Accurate R a.w η C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t, 1 ≤ t → ∀ z ∈ Icc (0:ℝ) 1, ‖(D.data x).locus t z‖ ≤ M := by
  obtain ⟨A,p⟩ := round_end D.right.front
  obtain ⟨T,j⟩ := eventually_atTop.1 (e.uniform_profile D b zero_lt_one)
  have h := e.fixed_interval D
  let M := D.data x
  have c : ContinuousOn M.elevation (Icc 1 T) :=
    fun r hr => (h.elevation_time M (zero_lt_one.trans_le hr.1)).continuousAt.continuousWithinAt
  have f : ContinuousOn (Function.uncurry M.height) (Icc 1 T ×ˢ Icc 0 1) :=
    (h.toRegular.Y_cont M).continuousOn.add
      (c.comp continuous_fst.continuousOn (fun _ hx => hx.1))
  have v : ContinuousOn (Function.uncurry M.locus) (Icc 1 T ×ˢ Icc 0 1) :=
    (Complex.continuous_ofReal.comp (h.toRegular.X_cont M)).continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn f).mul continuousOn_const)
  obtain ⟨K,k⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn v
  refine ⟨max K (A+2),le_max_of_le_right (by linarith [p.one]),?_⟩
  intro t ht z hz
  rcases le_total t T with a|a
  · exact le_max_of_le_left (k (t,z) ⟨⟨ht,a⟩,hz⟩)
  have r := norm_le_norm_sub_add (D.atLength x t (D.point x t z)) (D.rotated x t (D.point x t z))
  have u := r.trans (add_le_add (j t a _ (e.point_mem D t hz)).le
    ((D.rotated_norm x t _).le.trans (body_bound D.right.front p _)))
  rw [atLength,e.point_index D] at u
  exact le_max_of_le_right (u.trans_eq (by ring))

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Evolution.arc_disk

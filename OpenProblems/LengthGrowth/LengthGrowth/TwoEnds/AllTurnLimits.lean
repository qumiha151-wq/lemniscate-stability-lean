import LengthGrowth.TwoEnds.PhysicalCircle

/-! # Simultaneous length, bending, peak and spatial limits for each signed turning number -/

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

/-- Each prescribed signed turn occurs on a single pure normal flow carrying
the six simple inflections and every physical limit in Section 7. -/
theorem all_turn_limits :
    ∃ a : Profile, Matching.Front a ∧ Clear a ∧
      (115035/10^6 < a.w ∧ a.w < 115036/10^6) ∧
      ∀ n : ℤ, ∃ X Y θ K P S V, Quantitative a n X Y θ K P S V ∧
        CircularLimit (Winding.position X Y) V := by
  obtain ⟨a,h,c⟩ := clear_profile
  obtain ⟨η,C,B,_,_,_,_,q⟩ := trajectories h c
  refine ⟨a,h,c,h.freq,?_⟩
  intro j
  obtain ⟨R,k,v⟩ := (q.and (eventually_ge_atTop |(j:ℝ)*π|)).exists
  obtain ⟨D,x,Z,e⟩ := k j v
  exact ⟨_,_,_,_,_,_,_,e.quantitative D,e.circular D⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.all_turn_limits

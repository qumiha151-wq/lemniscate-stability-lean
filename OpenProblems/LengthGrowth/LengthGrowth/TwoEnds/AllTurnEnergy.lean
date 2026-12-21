import LengthGrowth.TwoEnds.SignedPeak

/-! # The three physical limits, finite energy correction and six inflections on the same flow in every class -/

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


structure Quantitative (a : Profile) (n : ℤ) (X Y θ K P S V : ℝ → ℝ → ℝ) : Prop extends
    Neumann.SmoothFlow n X Y θ K P S V where
  zeros : ∀ t, 0 ≤ t → SixSimple (signedK (X t) (Y t))
  growth : Tendsto (fun t : ℝ => planeLength (X t) (Y t) / (t^((1:ℝ)/4)*Real.log t))
    atTop (𝓝 (2*2^((1:ℝ)/4)*a.w))
  energy : EnergyLaws a 1 X Y K V

namespace System
variable (D : System a n R l m η C B)
variable {Z : ℝ → ℝ → ℝ}

theorem Trajectory.laws (h : D.Trajectory x Z) :
    EnergyLaws a 1 (afterOne ((D.data x).mx Z)) (afterOne ((D.data x).my Z))
      (afterOne ((D.data x).mkappa Z)) (afterOne ((D.data x).mv Z)) := by
  obtain ⟨b,p⟩ := Integrals.peak_data D.right.front
  exact ⟨Integrals.integrable D.right.front,h.expansion D,h.energy D,h.product D,
    fun t _ => (h.material.peak_arc _ (t+1)).1,h.maximum D,b,p⟩

theorem Trajectory.quantitative (h : D.Trajectory x Z) :
    Quantitative a n (afterOne ((D.data x).mx Z)) (afterOne ((D.data x).my Z))
      (afterOne ((D.data x).mθ n Z)) (afterOne ((D.data x).mkappa Z))
      (afterOne ((D.data x).mp Z)) (afterOne ((D.data x).ms Z)) (afterOne ((D.data x).mv Z)) :=
  ⟨h.material.smooth_flow _,fun _ ht => h.coordinates_six D ht,
    h.toEvolution.material_limit D h.material,h.laws D⟩

end System

theorem all_turn_energy :
    ∃ a : Profile, Matching.Front a ∧ Clear a ∧
      (115035/10^6 < a.w ∧ a.w < 115036/10^6) ∧
      ∀ n : ℤ, ∃ X Y θ K P S V, Quantitative a n X Y θ K P S V := by
  obtain ⟨a,h,c⟩ := clear_profile
  obtain ⟨η,C,B,_,_,_,_,q⟩ := trajectories h c
  refine ⟨a,h,c,h.freq,?_⟩
  intro j
  obtain ⟨R,k,v⟩ := (q.and (eventually_ge_atTop |(j:ℝ)*π|)).exists
  obtain ⟨D,x,Z,e⟩ := k j v
  exact ⟨_,_,_,_,_,_,_,e.quantitative D⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.laws
#print axioms LengthGrowth.TwoEnds.Motion.all_turn_energy

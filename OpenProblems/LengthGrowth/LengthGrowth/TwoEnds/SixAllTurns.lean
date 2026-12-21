import LengthGrowth.TwoEnds.SixEvolution

/-! # Every integer turn has a smooth normal flow with six simple inflections on every time slice -/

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


open Asymptotics

theorem six_all_turns :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℤ, ∃ X Y θ K P S V : ℝ → ℝ → ℝ,
      Neumann.SmoothFlow j X Y θ K P S V ∧
      (∀ t, 0 ≤ t → signedK (X t) (Y t) = K t ∧ SixSimple (signedK (X t) (Y t))) ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) /
        (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 c) ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) / t^((1:ℝ)/4)) atTop atTop ∧
      ¬ ((fun t => planeLength (X t) (Y t)) =O[atTop] (fun t : ℝ => t^((1:ℝ)/4))) := by
  obtain ⟨a,h,c⟩ := clear_profile
  obtain ⟨η,C,B,_,_,_,_,q⟩ := trajectories h c
  have hw : 0 < a.w := by linarith [h.freq.1]
  have hp : 0 < 2 * (2:ℝ)^((1:ℝ)/4) * a.w := by positivity
  refine ⟨_,hp,?_⟩
  intro j
  obtain ⟨R,k,v⟩ := (q.and (eventually_ge_atTop |(j:ℝ)*π|)).exists
  obtain ⟨D,x,Z,e⟩ := k j v
  have b := e.toEvolution.material_limit D e.material
  have d := growth_diverges (L := fun t => planeLength (afterOne ((D.data x).mx Z) t)
    (afterOne ((D.data x).my Z) t)) hp b
  have f := e.material.smooth_flow _
  exact ⟨_,_,_,_,_,_,_,f,fun t ht => ⟨f.toMaterial.signed ht,e.coordinates_six D ht⟩,
    b,d,growth_not_bigO d⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.six_all_turns

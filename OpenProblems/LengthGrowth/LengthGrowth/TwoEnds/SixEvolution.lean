import LengthGrowth.TwoEnds.MaterialDeterminant

/-! # The same family carries length growth and exactly six simple inflections in each turning class -/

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

variable {Z : ℝ → ℝ → ℝ}

structure Trajectory (x : Sources) (Z : ℝ → ℝ → ℝ) : Prop extends D.Evolution x where
  accurate : Accurate R a.w η C
  clear : Clear a
  material : (D.data x).Transported n Z

theorem Trajectory.six (h : D.Trajectory x Z) (ht : 0 ≤ t) :
    SixSimple (afterOne ((D.data x).mkappa Z) t) :=
  h.toEvolution.material_six D h.accurate h.clear h.material (add_nonneg ht zero_le_one)

theorem Trajectory.coordinates_six (h : D.Trajectory x Z) (ht : 0 ≤ t) :
    SixSimple (signedK (afterOne ((D.data x).mx Z) t) (afterOne ((D.data x).my Z) t)) := by
  rw [(h.material.smooth_flow _).toMaterial.signed ht]
  exact h.six D ht

end System

theorem trajectories (h : Matching.Front a) (c : Clear a) :
    ∃ η C B : ℝ, 0 < η ∧ η < a.w/1024 ∧ 1 ≤ C ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∀ n : ℤ, |(n:ℝ)*π| ≤ R →
        ∃ (D : System a n R (plusEnd n R) (minusEnd n R) η C B)
          (x : Sources) (Z : ℝ → ℝ → ℝ), D.Trajectory x Z := by
  obtain ⟨η,C,B,p,j,g,b,q⟩ := aligned_solution h
  have hp : 0 < a.w := by linarith [h.freq.1]
  refine ⟨η,C,B,p,j,g,b,?_⟩
  filter_upwards [q,eventually_accurate g hp j] with R v w
  intro n k
  obtain ⟨D,x,e,i⟩ := v n k
  obtain ⟨Z,r⟩ := i.transport_exists _
  exact ⟨D,x,Z,e,w,c,r⟩

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.coordinates_six
#print axioms LengthGrowth.TwoEnds.Motion.trajectories

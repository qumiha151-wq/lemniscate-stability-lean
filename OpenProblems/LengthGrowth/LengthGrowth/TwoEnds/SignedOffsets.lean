import LengthGrowth.TwoEnds.BendingCorrection

/-! # Constant terms in the length and energy expansions for the restarted physical trajectory -/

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

theorem width_asymptote (x : Sources) :
    ∃ d : ℝ, Tendsto (fun t => (D.data x).width (loopClock (t+1)) - a.w*Real.log t)
      atTop (𝓝 d) := by
  obtain ⟨c,v⟩ := D.stride_limit x
  refine ⟨2*c+a.w*Real.log 2,?_⟩
  have r := loopClock_top.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)
  apply (((v.comp r).const_mul 2).add ((clock_offset zero_le_one).const_mul a.w)).congr
  intro t
  simp only [Function.comp_apply,id_eq,Neumann.Data.stride]
  ring

def arcSize (x : Sources) (Z : ℝ → ℝ → ℝ) (t : ℝ) :=
  planeLength (afterOne ((D.data x).mx Z) t) (afterOne ((D.data x).my Z) t)

def bendEnergy (x : Sources) (Z : ℝ → ℝ → ℝ) (t : ℝ) :=
  Inflections.bending (afterOne ((D.data x).mkappa Z) t) (afterOne ((D.data x).mv Z) t)

theorem Trajectory.length_eq (h : D.Trajectory x Z) (ht : 0 ≤ t) :
    D.arcSize x Z t = 2*loopScale (t+1)*(D.data x).width (loopClock (t+1)) :=
  h.material.loop_length _ (add_nonneg ht zero_le_one)

theorem Trajectory.expansion (h : D.Trajectory x Z) :
    ∃ d : ℝ, Tendsto (fun t => D.arcSize x Z t/(2*loopScale (t+1)) - a.w*Real.log t)
        atTop (𝓝 d) ∧
      Tendsto (fun t => loopScale (t+1)*D.bendEnergy x Z t - a.w*Real.log t)
        atTop (𝓝 (d + 2*bendOffset a)) := by
  obtain ⟨d,p⟩ := D.width_asymptote x
  refine ⟨d,p.congr' ?_,?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [h.length_eq D ht,mul_div_cancel_left₀ _ (mul_pos two_pos (loopScale_pos _)).ne']
  have r := loopClock_top.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)
  apply (p.add ((h.energy_constant D).comp r)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,id_eq,bendEnergy]
  unfold afterOne
  rw [← h.bending_eq D (add_nonneg ht zero_le_one)]
  ring

end System
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.System.Trajectory.expansion

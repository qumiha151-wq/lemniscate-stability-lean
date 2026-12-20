import LengthGrowth.Inflections.BendingClock

/-! # The two affine asymptotes in physical logarithmic time -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open LengthGrowth.Winding

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ}
variable {W : LoopData} {Q : ℝ → ℝ → ℝ}

variable {Z : ℝ → ℝ → ℝ}
variable (e : Evolution a C R B η l W Q) (h : Labels Z)
variable {b : ℝ}

include e

theorem length_asymptote (hb : 0 ≤ b) :
    ∃ d : ℝ, Tendsto (fun t => 2*l (loopClock (t+b)) - a.w*Real.log t) atTop (𝓝 d) := by
  obtain ⟨c,v⟩ := e.flow.intercept
  refine ⟨2*c+a.w*Real.log 2,?_⟩
  have r := loopClock_top.comp (tendsto_atTop_add_const_right _ b tendsto_id)
  apply (((v.comp r).const_mul 2).add ((clock_offset hb).const_mul a.w)).congr
  intro t
  simp only [Function.comp_apply,id_eq]
  ring

include h

theorem energy_expansion (hb : 0 ≤ b) :
    ∃ d : ℝ, Tendsto (fun t => 2*l (loopClock (t+b)) - a.w*Real.log t) atTop (𝓝 d) ∧
      Tendsto (fun t => loopScale (t+b) * bending
        (restart b (relabel (physK W) Z) t)
        (restart b (relSpeed (physSpeed l) Z) t) - a.w*Real.log t) atTop
        (𝓝 (d + 2*bendOffset a)) := by
  obtain ⟨d,v⟩ := length_asymptote e hb
  refine ⟨d,v,?_⟩
  apply (v.add ((energy_constant e h).comp
    (tendsto_atTop_add_const_right _ b tendsto_id))).congr
  intro t
  simp only [Function.comp_apply,id_eq]
  change _ = loopScale (t+b) * bending
    (relabel (physK W) Z (t+b)) (relSpeed (physSpeed l) Z (t+b)) - _
  ring

theorem energy_limit (hb : 0 ≤ b) :
    Tendsto (fun t => dilation t * bending (restart b (relabel (physK W) Z) t)
      (restart b (relSpeed (physSpeed l) Z) t) / Real.log t) atTop (𝓝 a.w) := by
  obtain ⟨d,_,v⟩ := energy_expansion e h hb
  have u := log_normalize (f:=fun t => loopScale (t+b) * bending
    (restart b (relabel (physK W) Z) t) (restart b (relSpeed (physSpeed l) Z) t)) v
  have i := (scale_ratio hb).mul u
  rw [one_mul] at i
  apply i.congr
  intro t
  have p := loopScale_pos (t+b)
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ p.ne']

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.energy_expansion
#print axioms LengthGrowth.Inflections.energy_limit

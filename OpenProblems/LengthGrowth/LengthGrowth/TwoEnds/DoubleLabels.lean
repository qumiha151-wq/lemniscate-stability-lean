import LengthGrowth.TwoEnds.DoubleRows
import LengthGrowth.ActualFlow.PureLabels

/-! # Global material labels on the full period and their exact transport rate -/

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

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

variable {j : ℤ} {u σ : ℝ}

variable {Z : ℝ → ℝ → ℝ}

def flowField (r z : ℝ) := -M.drift (labelTime r) z / M.stride (labelTime r)

theorem field_period (r : ℝ) : Function.Periodic (M.flowField r) 4 := by
  intro z
  exact congrArg (fun x => -x / M.stride (labelTime r)) (twin_period 1 (M.B (labelTime r)) z)

theorem Solution.field_space (h : M.Solution) : AllSpace M.flowField := by
  have p : AllSpace (fun t => arcFold 1 (M.B (labelTime t))) :=
    AllSpace.of_jet (fun t => (h.odd_fold M (labelTime_pos t)).1)
      (fun n => (h.B_joint M n).retime labelTime_cont labelTime_pos)
  have q : AllSpace (fun _ z : ℝ => z/2) :=
    AllSpace.of_step (continuous_snd.div_const 2) (fun _ z => (hasDerivAt_id' z).div_const 2)
      (AllSpace.scalar (fun _ => 1/2) continuous_const)
  have c : Continuous (fun r => -(M.stride (labelTime r))⁻¹) :=
    (((h.toRegular.stride M).comp labelTime_cont).inv₀
      (fun r => (h.toRegular.stride_pos M _).ne')).neg
  have e : M.flowField = fun r z => M.drift (labelTime r) z * (-(M.stride (labelTime r))⁻¹) := by
    funext r z
    rw [flowField,div_eq_mul_inv,neg_mul,mul_neg]
  rw [e]
  exact (p.comp q).mul (AllSpace.scalar _ c)

theorem Solution.labels (h : M.Solution) : ∃ Z, OdeTrace M.flowField Z ∧ Labels (pureZ Z) := by
  have hv := h.field_space M
  have hp : (0:ℝ) < 4 := by norm_num
  obtain ⟨Z,hz⟩ := (odeData_of_periodic (hv 1) hp M.field_period).solve
  refine ⟨Z,hz,fun t _ => hz.smooth hv (loopClock t - 1),?_,?_⟩
  · intro t _
    obtain ⟨e,he,_,_,hs,_⟩ := hz.diffeo hv hp M.field_period (loopClock t - 1)
    rw [he] at hs
    exact hs
  exact fun t _ => hz.shift (odeData_of_periodic (hv 1) hp M.field_period)
    M.field_period (loopClock t - 1)

theorem label_velocity (hz : OdeTrace M.flowField Z) (ht : 1 ≤ t) (u : ℝ) :
    HasDerivAt (fun s => Z (s-1) u) (-M.drift t (Z (t-1) u) / M.stride t) t := by
  have e := (hz.rate (t-1) u).comp t ((hasDerivAt_id' t).sub_const 1)
  simp only [Function.comp_def,flowField,labelTime_eq (sub_nonneg.mpr ht),
    mul_one,show 1+(t-1) = t by ring] at e
  exact e

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.labels
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.label_velocity

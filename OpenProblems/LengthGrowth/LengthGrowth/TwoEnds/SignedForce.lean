import LengthGrowth.TwoEnds.NeumannClassical
import LengthGrowth.ActualFlow.ArcClose

/-! # Force, angular velocity and transport derivative for two freely moving ends -/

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

def bendForce (t z : ℝ) := M.jet 2 t z + M.V t z^3/2

def forceS (t z : ℝ) := M.jet 3 t z + 3/2*M.V t z^2*M.P t z

def spin (t z : ℝ) := -M.forceS t z + M.V t z*M.B t z

theorem Solution.force_cont (h : M.Solution) : ArcLocal M.bendForce := by
  intro a T ha hT
  exact (h.rows M ha hT 2 0).base.cont.add ((h.curvature.continuousOn.pow 3).div_const _)

theorem Solution.spin_cont (h : M.Solution) : ArcLocal M.spin := by
  intro a T ha hT
  exact ((h.rows M ha hT 3 0).base.cont.add ((continuousOn_const.mul
    (h.curvature.continuousOn.pow 2)).mul h.slope.continuousOn)).neg.add
      (h.curvature.continuousOn.mul h.transport.continuousOn)

theorem Solution.spin_edges (h : M.Solution) (ht : 0 < t) :
    M.spin t 0 = 0 ∧ M.spin t 1 = 0 := by
  obtain ⟨u,v⟩ := h.odd M ht (show Odd 3 by decide)
  obtain ⟨j,k⟩ := h.flat t ht.le
  obtain ⟨p,q⟩ := h.edges t ht.le
  simp [spin,forceS,u,v,j,k,p,q]

theorem Solution.dforce (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (M.bendForce t) (M.width t * M.forceS t z) (Icc 0 1) z := by
  apply ((h.derive M ht 2 hz).add (((h.spatial t ht.le z hz).pow 3).div_const 2)).congr_deriv
  simp only [forceS, Nat.cast_ofNat]
  ring

theorem Solution.dB (h : M.Solution) (ht : 0 < t) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (M.B t) (M.width t * (1/2 - M.V t z * M.bendForce t z) + M.speed t)
      (Icc 0 1) z := by
  have v := intervalIntegral.integral_hasDerivAt_right
    (((h.toRegular.density M).uncurry_left t).intervalIntegrable (0:ℝ) z)
    (((h.toRegular.density M).uncurry_left t).stronglyMeasurableAtFilter _ _)
    ((h.toRegular.density M).uncurry_left t).continuousAt
  have p := (v.sub ((hasDerivAt_id' z).mul_const (∫ y in (0:ℝ)..1, M.density t y))).hasDerivWithinAt
      (s := Icc 0 1)
  have b := p.sub ((h.spatial t ht.le z hz).mul (h.dP M ht hz))
  apply (b.congr (fun y hy => h.flux t ht.le y hy) (h.flux t ht.le z hz)).congr_deriv
  simp only [speed,bendForce,density,Wing.energy]
  ring

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.dB

import Migration.FlowBidirectional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Turn
open Plane.Inverse
/-- Translation with constant velocity 1 and constant drift v in the label. -/
structure Profile where
  X : ℝ → ℂ
  G : ℝ → ℂ
  W : ℝ → ℂ
  v : ℝ
  dx : ∀ a, HasDerivAt X (G a) a
  flux : ∀ a, W a = (‖G a‖^2)⁻¹ • G a
  up : ∀ a, 0 < (W a).im
  dw : ∀ a, HasDerivAt W ((‖G a‖^2) • (v • G a - 1)) a

namespace Profile
variable (p : Profile) (a : ℝ)

def Y (t x : ℝ) := (t:ℂ) + p.X (x-p.v*t)

theorem solid : p.G a ≠ 0 := by
  have h := p.up a
  rw [p.flux a] at h
  intro e
  simp [e] at h

theorem solidW : p.W a ≠ 0 := by
  have h := p.up a
  intro e
  simp [e] at h

theorem dual : p.G a = (‖p.W a‖^2)⁻¹ • p.W a := by
  have v := norm_pos_iff.mpr (p.solid a)
  rw [p.flux,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (‖p.G a‖^2)⁻¹),smul_smul]
  rw [show ((‖p.G a‖^2)⁻¹ * ‖p.G a‖)^2 = (‖p.G a‖^2)⁻¹ by field_simp,
    inv_inv,mul_inv_cancel₀ (by positivity : ‖p.G a‖^2 ≠ 0),one_smul]

theorem speed : ‖p.G a‖^2 = (‖p.W a‖^2)⁻¹ := by
  have h := norm_pos_iff.mpr (p.solidW a)
  rw [p.dual,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (‖p.W a‖^2)⁻¹)]
  field_simp

theorem space (t x : ℝ) : HasDerivAt (p.Y t) (p.G (x-p.v*t)) x :=
  by
    have h := ((p.dx _).scomp x ((hasDerivAt_id' x).sub_const (p.v*t))).const_add (t:ℂ)
    rw [one_smul] at h
    exact h

theorem time (t x : ℝ) :
    HasDerivAt (fun u => p.Y u x) (1-p.v • p.G (x-p.v*t)) t := by
  have k : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t :=
    Plane.Tip.parts (hasDerivAt_id' t) (hasDerivAt_const t 0)
  convert k.add ((p.dx _).scomp t (((hasDerivAt_id' t).const_mul p.v).const_sub x))
    using 1 <;> try rfl
  simp [sub_eq_add_neg]

theorem solution (t : ℝ) : Graph.Phase t p.Y := by
  intro x
  have a := p.space t x
  have b := p.time t x
  have s := p.solid (x-p.v*t)
  have h (u : ℝ) : (‖deriv (p.Y t) u‖^2)⁻¹ • deriv (p.Y t) u = p.W (u-p.v*t) := by
    rw [(p.space t u).deriv,p.flux]
  have m := (p.dw _).scomp x ((hasDerivAt_id' x).sub_const (p.v*t))
  simp only [h,a.deriv,b.deriv]
  refine ⟨s,b.differentiableAt,a.differentiableAt,m.differentiableAt,?_⟩
  have w := pow_ne_zero 2 (norm_ne_zero_iff.mpr s)
  change _ = -((‖p.G (x-p.v*t)‖^2)⁻¹ • deriv (p.W ∘ fun u => u-p.v*t) x)
  rw [m.deriv,one_smul,inv_smul_smul₀ w,neg_sub]
end Profile

end Turn

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Turn.Profile.dual
#print axioms MigrationGeometry.Chart.Turn.Profile.solution

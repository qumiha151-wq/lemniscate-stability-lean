import LengthGrowth.TwoEnds.NeumannProjection

/-! # Even curvature and odd slope and transport at both ends -/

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

theorem Solution.start (h : M.Solution) (ha : 0 ≤ a) (T : ℝ) :
    Strip a T 1 false false M.V := by
  refine Strip.of_step ⟨h.curvature.continuousOn,by simp,by simp⟩
    (g := fun t z => M.width t*M.P t z)
    (fun t ht z hz => h.spatial t (ha.trans ht.1) z hz) ?_
  exact Strip.scalar (n := 0) (f := M.P)
    ⟨h.slope.continuousOn,fun _ _ ht => (h.flat _ (ha.trans ht.1)).1,
      fun _ _ ht => (h.flat _ (ha.trans ht.1)).2⟩ h.toRegular.width

theorem Solution.stripP (h : M.Solution) (ha : 0 ≤ a) (v : Strip a T (n+1) false false M.V) :
    Strip a T n true true M.P := by
  obtain ⟨f,j,k⟩ := v.step
  apply (k.scalar (h.toRegular.width.inv₀ (fun t => (h.positive t).ne'))).congr
  intro t ht z hz
  have e := uniqueDiffOn_Icc zero_lt_one z hz
  rw [← (j t ht z hz).derivWithin e,(h.spatial t (ha.trans ht.1) z hz).derivWithin e,
    Pi.inv_apply,inv_mul_cancel_left₀ (h.positive t).ne']

theorem Solution.stripE (h : M.Solution) (ha : 0 ≤ a) (v : Strip a T (n+1) false false M.V) :
    Strip a T n false false M.density := by
  have p := h.stripP M ha v
  have u := v.down.square.square
  have j := ((Strip.constant a T n (continuous_const (y := (1:ℝ)))).sub u).scalar
    (continuous_const (y := (1/2:ℝ)))
  apply ((p.square.add j).scalar h.toRegular.width).congr
  intro t _ z _
  simp only [density,Wing.energy,Pi.add_apply,Pi.sub_apply]
  ring

theorem Solution.stripB (h : M.Solution) (ha : 0 ≤ a) (v : Strip a T (n+1) false false M.V) :
    Strip a T n true true M.B := by
  have p := h.stripP M ha v
  have j := ((h.stripE M ha v).primitive (h.toRegular.density M)).down
  exact (j.sub (v.down.mul p)).congr fun t ht z hz => (h.flux t (ha.trans ht.1) z hz).symm

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.stripB

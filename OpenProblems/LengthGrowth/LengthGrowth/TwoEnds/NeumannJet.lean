import LengthGrowth.TwoEnds.NeumannSmoothing
import LengthGrowth.ActualFlow.StripDeriv

/-! # Canonical arclength derivatives on the closed unit interval -/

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

def jet (r : ℕ) (t z : ℝ) := (M.width t)⁻¹^r * stripJet M.V r t z

@[simp] theorem jet_zero : M.jet 0 = M.V := by
  funext t z
  rw [jet,stripJet_zero,pow_zero,one_mul]

theorem Solution.rows (h : M.Solution) (ha : 0 < a) (ht : a ≤ T) (r n : ℕ) :
    Strip a T n (if Even r then false else true) (if Even r then false else true) (M.jet r) := by
  have v := (h.spatial_orders M ha ht (n+r)).1.jet (show r ≤ n+r by omega)
  rw [Nat.add_sub_cancel] at v
  exact v.scalar ((h.toRegular.width.inv₀ (fun t => (h.positive t).ne')).pow r)

theorem Solution.row (h : M.Solution) (ht : 0 < t) (r : ℕ) :
    ContinuousOn (M.jet r t) (Icc 0 1) :=
  (h.rows M ht le_rfl r 0).base.slice (left_mem_Icc.mpr le_rfl)

theorem Solution.derive (h : M.Solution) (ht : 0 < t) (r : ℕ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (M.jet r t) (M.width t*M.jet (r+1) t z) (Icc 0 1) z := by
  have j := (h.positive_orders M ht le_rfl r).has_jet (lt_add_one r) t
    (left_mem_Icc.mpr le_rfl) z hz
  apply (j.const_mul ((M.width t)⁻¹^r)).congr_deriv
  rw [jet,pow_succ,← mul_assoc,mul_left_comm (M.width t),mul_inv_cancel₀ (h.positive t).ne',mul_one]

theorem Solution.first (h : M.Solution) (ht : 0 < t) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    M.jet 1 t z = M.P t z := by
  have j := h.derive M ht 0 hz
  rw [jet_zero] at j
  have d := uniqueDiffOn_Icc_zero_one z hz
  exact mul_left_cancel₀ (h.positive t).ne'
    ((j.derivWithin d).symm.trans ((h.spatial t ht.le z hz).derivWithin d))

theorem Solution.odd (h : M.Solution) (ht : 0 < t) {r : ℕ} (hr : Odd r) :
    M.jet r t 0 = 0 ∧ M.jet r t 1 = 0 := by
  have q := (h.rows M ht le_rfl r 0).base
  rw [if_neg (Nat.not_even_iff_odd.mpr hr)] at q
  exact ⟨q.left rfl _ (left_mem_Icc.mpr le_rfl),q.right rfl _ (right_mem_Icc.mpr le_rfl)⟩

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.derive
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.odd

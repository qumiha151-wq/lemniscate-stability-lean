import Migration.ScalarBarrier
import Migration.ScalarEnvelope
import Migration.ScalarTable

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace AngularPiece


open Twin

/-- Two local tests in the unit forward parameter x = 1-s/S.
Both concern only the angle on this panel, without a time derivative
of that angle or a reconstructed physical quantity. -/
structure Pass (p : AngularPiece) (v : Twin) : Prop where
  energy : ∀ s ∈ Icc 0 p.S,
    |p.S * logRate (p.f s) + v.E.slope (1-s/p.S)| ≤ 1/50000
  drift : ∀ s ∈ Ioo 0 p.S,
    p.S * ((centerRate (p.f s)).im + logRate (p.f s) * v.B.eval (1-s/p.S))
      ≤ v.B.slope (1-s/p.S)

namespace Pass

variable {p : AngularPiece} {v : Twin}

theorem error (h : p.Pass v) (s : ℝ) (hs : s ∈ Icc 0 p.S) :
    |logRate (p.f s) - deriv (p.pull v.E) s| ≤ (1/50000)/p.S := by
  rw [le_div_iff₀ p.size,mul_comm,← abs_of_pos p.size,← abs_mul,mul_sub,pull_deriv,sub_neg_eq_add]
  exact h.energy s hs

theorem signed (h : p.Pass v) (s : ℝ) (hs : s ∈ Ioo 0 p.S) :
    p.comparison (p.pull v.B) s ≤ 0 := by
  apply le_of_mul_le_mul_left _ p.size
  rw [comparison,mul_add,pull_deriv,mul_zero,← sub_eq_add_neg]
  exact sub_nonpos.mpr (h.drift s hs)

end Pass

def AllPass (F : ℕ → AngularPiece) := ∀ i ≤ 453, (F i).Pass (row i)

namespace AllPass
variable {F : ℕ → AngularPiece}

theorem barrier (h : AllPass F) :
    Barrier F 453 (fun i => (F i).pull (row i).B) := by
  refine ⟨fun i _ => pull_diff _ _,?_,?_,fun i hi => (h i hi).signed,?_⟩
  · rw [pull_end,Twin.initial.2]
    norm_num
  · intro i hi
    rw [pull_end,pull_zero,(Twin.valid hi.le).2.2]
  · rw [pull_zero,Twin.ending.2]
    norm_num

theorem log_estimate (h : AllPass F) {i : ℕ} (hi : i ≤ 453)
    {s : ℝ} (hs : s ∈ Icc 0 (F i).S) :
    |(F i).logScale (right F 453 i) s - (F i).pull (row i).E s| ≤ 454/50000 := by
  have a := log_chain_uniform F 453 (E:=fun j => (F j).pull (row j).E)
    (b:=fun j => (1/50000)/(F j).S)
    (by rw [pull_end,Twin.initial.1]; norm_num)
    (fun j hj => by rw [pull_end,pull_zero,(Twin.valid hj.le).2.1])
    (fun j _ u _ => pull_diff _ _ u)
    (fun j hj => (h j hj).error) hi hs
  refine a.trans ?_
  simp_rw [fun j => div_mul_cancel₀ ((1:ℝ)/50000) (F j).size.ne']
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  norm_num

end AllPass

end AngularPiece


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Pass.error
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Pass.signed
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.barrier
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.AllPass.log_estimate

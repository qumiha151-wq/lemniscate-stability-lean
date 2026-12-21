import LengthGrowth.TwoEnds.DoubleLocal

/-! # The reflected curvature and drift have jointly continuous spatial derivatives to every order -/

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

theorem Solution.Kjet_local (h : M.Solution) (r : ℕ) : LoopLocal (M.Kjet r) := by
  apply twin_local (r := r) (f := M.jet r)
  · exact fun _ _ ha hT => (h.rows M ha hT r 0).base.cont
  · intro t ht
    exact continuous_iff_continuousAt.mpr fun z => (h.Kjet_d M ht r z).continuousAt

theorem Solution.K_joint (h : M.Solution) (r : ℕ) :
    LoopLocal (fun t => iteratedDeriv r (M.K t)) := by
  intro a T ha hT
  have c := (h.toRegular.stride M).pow r
  apply ((c.comp continuous_fst).continuousOn.mul (h.Kjet_local M r ha hT)).congr
  intro p hp
  exact congrFun (h.K_deriv M (ha.trans_le hp.1.1) r) p.2

theorem Solution.odd_fold (h : M.Solution) (ht : 0 < t) :
    ContDiff ℝ ∞ (arcFold 1 (M.B t)) ∧ ∀ r : ℕ,
      iteratedDeriv r (arcFold 1 (M.B t)) = arcFold (r+1) (stripJet M.B r t) :=
  arcFold_of_strip (fun n => (h.spatial_orders M ht le_rfl n).2.2) (left_mem_Icc.mpr le_rfl)

theorem Solution.B_joint (h : M.Solution) (r : ℕ) :
    LoopLocal (fun t => iteratedDeriv r (arcFold 1 (M.B t))) := by
  have hf : ArcLocal (stripJet M.B r) :=
    fun _ _ ha hT => (((h.spatial_orders M ha hT r).2.2).jet le_rfl).base.cont
  have hc : LoopLocal (fun t => arcFold (r+1) (stripJet M.B r t)) := by
    apply hf.fold_cont
    intro t ht
    rw [← (h.odd_fold M ht).2 r]
    exact (contDiff_infty.mp (h.odd_fold M ht).1 r).continuous_iteratedDeriv' r
  intro a T ha hT
  apply (hc ha hT).congr
  intro p hp
  exact congrFun ((h.odd_fold M (ha.trans_le hp.1.1)).2 r) p.2

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.K_joint
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.B_joint

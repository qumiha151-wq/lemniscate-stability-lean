import LengthGrowth.TwoEnds.SixAllTurns
import LengthGrowth.Inflections.SixPhysicalLimits

/-! # Profile maximum and integrable squared-curvature defect from the front alone -/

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

namespace Integrals
open LengthGrowth.Winding

theorem absolute_max (h : Matching.Front a) :
    ∃ s ∈ Icc (0:ℝ) 112, 7/5 < |a.k s| ∧ ∀ x, |a.k x| ≤ |a.k s| := by
  obtain ⟨s,i,d⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 112 by norm_num)) (cont_k a).abs.continuousOn
  obtain ⟨z,j,v⟩ := overshoot h
  have p : 7/5 < |a.k s| := v.trans_le (d (show z ∈ Icc (0:ℝ) 112 from ⟨j.1,by linarith [j.2]⟩))
  have g (x) (hx : 0 ≤ x) : |a.k x| ≤ |a.k s| := by
    rcases le_total x 112 with u|u
    · exact d ⟨hx,u⟩
    have r : ‖a.k x-1‖ ≤ 2/10^10 * Real.exp (-(x-112)/8) :=
      (norm_le_pi_norm _ (0:Fin 4)).trans (h.decay x u)
    have b : Real.exp (-(x-112)/8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_eq_abs,abs_le] at r
    rw [abs_le]
    constructor <;> linarith
  refine ⟨s,i,p,fun x => ?_⟩
  rcases le_total 0 x with m|m
  · exact g x m
  simpa only [(h.parity x).1,abs_neg] using g (-x) (neg_nonneg.mpr m)


theorem peak_data (v : Matching.Front a) :
    7/5 < peak a.k ∧ ∃ s ∈ Icc (0:ℝ) 112, |a.k s| = peak a.k ∧ ∀ x, |a.k x| ≤ |a.k s| := by
  obtain ⟨s,i,p,g⟩ := absolute_max v
  have j : IsGreatest (range (fun x => |a.k x|)) |a.k s| := by
    refine ⟨⟨s,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    exact g x
  unfold peak
  rw [j.csSup_eq]
  exact ⟨p,s,i,rfl,g⟩

theorem peak_le (h : Matching.Front a) (x : ℝ) : |a.k x| ≤ peak a.k := by
  obtain ⟨_,_,e,q⟩ := (peak_data h).2
  exact (q x).trans_eq e

theorem integrable (h : Matching.Front a) :
    IntegrableOn (fun s => (a.k s)^2-1) (Ioi (0:ℝ)) := by
  have c := cont_k a
  apply ((front_integrable h).mul_const (peak a.k+1)).mono'
    ((c.pow 2).sub continuous_const).aestronglyMeasurable
  refine Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.pow_apply,show a.k s^2 - 1 = (a.k s - 1)*(a.k s + 1) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add_left (peak_le h s) _)) (abs_nonneg _)

end Integrals
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Integrals.peak_data
#print axioms LengthGrowth.TwoEnds.Motion.Integrals.integrable

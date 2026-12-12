import LengthGrowth.ActualFlow.ReadGapSub
import LengthGrowth.ActualFlow.ReadGapCost
import LengthGrowth.ActualFlow.ReadMain

/-! The weighted time budget for the complete affine perturbation.
In a difference of two responses the common length is frozen at the
first response before estimating the change of length in the second. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 950000

namespace ReadFamily

variable {a : Profile} {R D η K M N J ρ F T C E : ℝ}
  (S : ReadFamily a R D η K M N J ρ F T)
  {g j : Forcing}

def gapAt (g j : Forcing) (t : ℝ) :=
  scaleGap a (lengthAt R a.w t) (S.offset g t) (S.u j t)

def gap (g : Forcing) := S.gapAt g g

theorem gap_mem (ha : Matching.Front a) (H : LocalControl a C)
    (hg : readBall a R D η K M N J ρ g) :
    ∀ᵐ t ∂half, MemLp (S.gap g t) 2 (endMeasure (lengthAt R a.w t)) :=
  (S.gap_square ha H hg).mono fun _ ht => ht.1

theorem gap_input (ha : Matching.Front a) (H : LocalControl a C)
    (hg : readBall a R D η K M N J ρ g) (j : Forcing) :
    ∀ᵐ t ∂half,
      MemLp ((S.gap g - S.gapAt g j) t) 2 (endMeasure (lengthAt R a.w t)) ∧
      (∫ x in Ioc (0:ℝ) (lengthAt R a.w t), ((S.gap g - S.gapAt g j) t x)^2) ≤
        100 * (gapConstant a C)^2 * (nearScale (lengthAt R a.w t) (S.offset g t))^2 *
          ∑ i : Fin 5, (endNorm (lengthAt R a.w t)
            (S.init.P.pathJet g t i - S.init.P.pathJet j t i))^2 := by
  have hm (f : Forcing) :
      ∀ᵐ t ∂half, ∀ i : Fin 5, MemLp (S.init.P.pathJet f t i) 2 (endMeasure (lengthAt R a.w t)) :=
    ae_all_iff.mpr (S.init.P.pathJet_mem (S.domain.bounds S.init.modes) f)
  filter_upwards [(S.spatial g).space,(S.spatial j).space,hm g,hm j] with t hu hv h₁ h₂
  have hL : 1 ≤ lengthAt R a.w t := by linarith only [S.domain.ready.long t]
  have hi := H.square_slice_diff (U := S.init.P.pathJet g t) (V := S.init.P.pathJet j t)
    ha hL ((S.law hg).small t) hu hv h₁ h₂
  have hz (f : Forcing) : S.init.P.pathJet f t 0 = S.u f t := rfl
  rw [hz g,hz j] at hi
  simp only [Pi.sub_apply,gap,gapAt]
  exact hi

theorem gap_length (ha : Matching.Front a) (H : LocalControl a C)
    (hg : readBall a R D η K M N J ρ g) (hj : readBall a R D η K M N J ρ j) :
    ∀ᵐ t ∂half,
      MemLp ((S.gap j - S.gapAt g j) t) 2 (endMeasure (lengthAt R a.w t)) ∧
      (∫ x in Ioc (0:ℝ) (lengthAt R a.w t), ((S.gap j - S.gapAt g j) t x)^2) ≤
        100 * (gapConstant a C)^2 * (S.offset j t - S.offset g t)^2 *
          ∑ i : Fin 5, (endNorm (lengthAt R a.w t) (S.init.P.pathJet j t i))^2 := by
  have hm := ae_all_iff.mpr (S.init.P.pathJet_mem (S.domain.bounds S.init.modes) j)
  filter_upwards [(S.spatial j).space,hm] with t hu hi
  have hL : 1 ≤ lengthAt R a.w t := by linarith only [S.domain.ready.long t]
  exact H.square_lip_jet ha hL ((S.law hj).small t) ((S.law hg).small t) hu.c₀ hi hu.identify

private theorem gap_energy (hg : readBall a R D η K M N J ρ g) (i : Fin 5) :
    Integrable (fun t => (Real.exp (η*t) * endNorm (lengthAt R a.w t)
      (S.init.P.pathJet g t i))^2) half ∧
    (∫ t, (Real.exp (η*t) * endNorm (lengthAt R a.w t)
      (S.init.P.pathJet g t i))^2 ∂half) ≤ (2*S.amount g)^2 := by
  rw [amount,readAmount, ← mul_assoc]
  exact S.init.P.pathJet_energy (S.domain.bounds S.init.modes) g (S.domain.small hg) i

theorem gap_budget (ha : Matching.Front a) (H : LocalControl a C)
    (hg : readBall a R D η K M N J ρ g)
    (hE : ∀ t, nearScale (lengthAt R a.w t) (S.offset g t) ≤ E) :
    sourceBudget R a.w η (S.gap g) (32 * gapConstant a C * E * (2 * S.amount g)) := by
  have hG : 0 ≤ gapConstant a C := by have hp := H.pos; unfold gapConstant; positivity
  have he : 0 ≤ E := (nearScale_pos _ _).le.trans (hE 0)
  refine sourceBudget.five_single ?_ hG he (mul_nonneg (by norm_num) (S.nonneg g))
  refine sourceBudget.five_rows
    (r := fun t => nearScale (lengthAt R a.w t) (S.offset g t))
    (U := S.init.P.pathJet g) (fun t => ?_) ?_ (S.gap_energy hg)
  · rw [abs_of_pos (nearScale_pos _ _)]
    exact hE t
  exact (S.gap_square ha H hg).mono fun _ ht => ht.2

theorem gap_budget_diff (ha : Matching.Front a) (H : LocalControl a C)
    (hg : readBall a R D η K M N J ρ g) (hj : readBall a R D η K M N J ρ j)
    (hE : ∀ t, nearScale (lengthAt R a.w t) (S.offset g t) ≤ E) :
    sourceBudget R a.w η (S.gap g - S.gap j)
      (32 * gapConstant a C * (E * (2 * readCost K M N S.init.C * ‖g-j‖) +
        (sensitivity D a.w η K M N J * (Real.sqrt R * ‖g-j‖)) * (2 * S.amount j))) := by
  have hi := S.gap_input ha H hg j
  have hl := S.gap_length ha H hg hj
  have hG : 0 ≤ gapConstant a C := by have hp := H.pos; unfold gapConstant; positivity
  have he : 0 ≤ E := (nearScale_pos _ _).le.trans (hE 0)
  have hB : 0 ≤ 2 * readCost K M N S.init.C * ‖g-j‖ := by
    have hc := (S.domain.bounds S.init.modes).cost_pos S.domain.cost S.init.C
    positivity
  have hC : 0 ≤ sensitivity D a.w η K M N J * (Real.sqrt R * ‖g-j‖) :=
    (abs_nonneg _).trans ((S.lip hg hj).2 0)
  have hD := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (S.nonneg j)
  rw [← sub_sub_sub_cancel_right (S.gap g) (S.gap j) (S.gapAt g j)]
  refine sourceBudget.five_diff ?_ ?_ (hi.mono fun _ ht => ht.1) (hl.mono fun _ ht => ht.1)
    hG he hB hC hD
  · refine sourceBudget.five_rows
      (r := fun t => nearScale (lengthAt R a.w t) (S.offset g t))
      (U := fun t i => S.init.P.pathJet g t i - S.init.P.pathJet j t i)
      (fun t => ?_) (hi.mono fun _ ht => ht.2) ?_
    · rw [abs_of_pos (nearScale_pos _ _)]
      exact hE t
    exact S.init.P.pathJet_energy_diff (S.domain.bounds S.init.modes) g j
      (S.domain.small hg) (S.domain.small hj)
  refine sourceBudget.five_rows (r := fun t => S.offset j t - S.offset g t)
    (U := S.init.P.pathJet j) (fun t => ?_) (hl.mono fun _ ht => ht.2) (S.gap_energy hj)
  rw [abs_sub_comm]
  exact (S.lip hg hj).2 t

end ReadFamily
#print axioms ReadFamily.gap_input
#print axioms ReadFamily.gap_length
#print axioms ReadFamily.gap_budget
#print axioms ReadFamily.gap_budget_diff
end LengthGrowth.RotatingFront.Rows.Join

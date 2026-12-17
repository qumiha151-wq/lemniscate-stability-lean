import LengthGrowth.Winding.Force
import LengthGrowth.ActualFlow.ReadMain

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open MeasureTheory
variable {a : Profile} {R η C K ρ M N D J F T : ℝ} {P : ℝ → ℂ} {g : Forcing}

/-- The cutoff and the response admit a common pointwise bound, also at
the two reflection points. No a.e. representative is used. -/
theorem field_gap {L w t z : ℝ} (e : RoundEnd a.k P C) (hη : η ≤ a.w/64)
    (ht : 0 ≤ t) (hl : 1 ≤ L) (hw : a.w*t ≤ L)
    (hv : |w| ≤ M * Real.exp (-η*t)) (hz : z ∈ Icc (0:ℝ) 1) :
    |truncated a L (L*z) + w - a.k (L*z)| ≤ (C+M) * Real.exp (-η*t) := by
  unfold truncated
  rw [show 1 + core L (L*z) * (a.k (L*z)-1) + w - a.k (L*z) =
    (core L (L*z)-1)*(a.k (L*z)-1)+w by ring,add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add _ hv
  have hc : 0 ≤ C := zero_le_one.trans e.one
  rcases le_total (L*z) (L/8) with hs|hs
  · rw [core_one hl hs,sub_self,zero_mul,abs_zero]
    positivity
  have h : |core L (L*z)-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [core_nonneg L (L*z),core_le_one L (L*z)]
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) h).trans
  apply (e.curve _ (mul_nonneg (zero_le_one.trans hl) hz.1)).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    linarith only [hw,hs,mul_le_mul_of_nonneg_right hη ht])) hc

theorem read_gap (e : RoundEnd a.k P C) (hw : 0 < a.w) (hη : η ≤ a.w/64)
    (hR : 2 ≤ R) (S : ReadFamily a R D η K M N J ρ F T)
    (hg : readBall a R D η K M N J ρ g) {t z : ℝ} (ht : 0 ≤ t) (hz : z ∈ Icc (0:ℝ) 1) :
    let L := lengthAt R a.w t
    let l := actualQuarter a R (S.offset g) t
    |truncated a l (l*z) + S.u g t (L*z) - a.k (l*z)| ≤
      (C + S.amount g) * Real.exp (-η*t) := by
  dsimp only
  have hl := (abs_le.mp ((S.law hg).small t)).1
  have hp : 0 ≤ lengthAt R a.w t := (by linarith : 0 ≤ R).trans (length_min hw.le _ _)
  have hm : lengthAt R a.w t * z ∈ Icc (0:ℝ) (lengthAt R a.w t) :=
    ⟨mul_nonneg hp hz.1,mul_le_of_le_one_right hp hz.2⟩
  refine field_gap e hη ht ?_ ?_
    (S.init.P.path_point (S.domain.bounds S.init.modes) g (S.domain.small hg) ht hm) hz
  · unfold actualQuarter
    linarith [length_min hw.le R t]
  · unfold actualQuarter lengthAt
    rw [max_eq_left ht]
    linarith

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.field_gap
#print axioms LengthGrowth.Winding.read_gap

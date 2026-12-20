import LengthGrowth.TwoEnds.SmoothReturn
import LengthGrowth.ActualFlow.ScaleJets

/-! # Smoothness of independently truncated arcs through their common center and both exterior seams -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

variable {u : ℝ → ℝ} {d : ℝ}


theorem smooth_cut (ha : Matching.Front a) (m : 1 ≤ M) (l : 1 ≤ L) :
    ContDiff ℝ ∞ (joinedCut a M L) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (-(1:ℝ)/8) x with j|j
  · apply (truncated_smooth a L).contDiffAt.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds j] with y hy
    unfold joinedCut
    split
    · rfl
    next h =>
      rw [truncated,truncated,core_one m (by linarith : -y ≤ M/8),
        core_one l (by linarith : y ≤ L/8),(ha.parity y).1]
      ring
  have c : ContDiff ℝ ∞ (fun x => -truncated a M (-x)) :=
    ((truncated_smooth a M).comp contDiff_id.neg).neg
  apply c.contDiffAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (by linarith : x < 0)] with y hy
  exact if_neg (not_le.mpr hy)

def doubled (M L : ℝ) (k : ℝ → ℝ) := folded (k ∘ across M L)

theorem smooth_doubled (ha : Matching.Front a) (m : 384 ≤ M) (l : 384 ≤ L)
    (p : FixedSize u L d) : ContDiff ℝ ∞ (doubled M L (joinedCut a M L+u)) := by
  have i : 1 ≤ M := by linarith
  have j : 1 ≤ L := by linarith
  have c : ContDiff ℝ ∞ (across M L) := by unfold across; fun_prop
  have a' := across_arc (by linarith : 0 < M+L)
  apply smooth_folded (b:=-1) (d:=1) (((smooth_cut ha i j).add p.1).comp c)
  · have v : across M L 0 < -M/5 := by rw [a'.left]; linarith
    filter_upwards [c.continuous.continuousAt.eventually (gt_mem_nhds v)] with x hx
    have t := p.2.1 (across M L x) (Or.inl (by linarith))
    rw [Function.comp_apply,t.eq_of_nhds,Pi.zero_apply,add_zero,joinedCut,
      if_neg (by linarith : ¬ 0 ≤ across M L x),truncated,core_zero i
        (by linarith : M/5 ≤ -across M L x),zero_mul,add_zero]
  have v : 3*L/4 < across M L 2 := by rw [a'.right]; linarith
  filter_upwards [c.continuous.continuousAt.eventually (lt_mem_nhds v)] with x hx
  have t := p.2.1 (across M L x) (Or.inr hx)
  rw [Function.comp_apply,t.eq_of_nhds,Pi.zero_apply,add_zero,joinedCut,
    if_pos (by linarith : 0 ≤ across M L x),truncated,core_zero j
      (by linarith : L/5 ≤ across M L x),zero_mul,add_zero]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.smooth_cut
#print axioms LengthGrowth.TwoEnds.smooth_doubled

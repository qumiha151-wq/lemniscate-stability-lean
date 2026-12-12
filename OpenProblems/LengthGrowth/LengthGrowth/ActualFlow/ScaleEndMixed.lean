import LengthGrowth.ActualFlow.ScaleEndPair
import LengthGrowth.ActualFlow.ScaleEndChange
import LengthGrowth.ActualFlow.ScaleEndRatio
import LengthGrowth.ActualFlow.ScaleEndPoly

/-! Control of the actual length law allowing both arguments to vary. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


structure EndSlice (L : ℝ) (u v : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 L)
  mem : MemLp v 2 (endMeasure L)
  diff : ∀ᵐ x ∂endMeasure L, HasDerivAt u (v x) x
  right : HasDerivAt u 0 L
  size : ∀ᵐ x ∂endMeasure L, |u x| ≤ 1

variable {a : Profile} {L b c : ℝ} {u v w z : ℝ → ℝ}

theorem EndSlice.mem_left (hu : EndSlice L u v) : MemLp u 2 (endMeasure L) :=
  (memLp_two_iff_integrable_sq ((hu.cont.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc)).mpr (((hu.cont.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)

def endSize (L : ℝ) (u v : ℝ → ℝ) :=
  (Real.sqrt L + endNorm L v) * (endNorm L u + endNorm L v)

theorem endTermAt_change (h : Matching.Front a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ {u v : ℝ → ℝ}, EndSlice L u v →
        |(∫ x in (0:ℝ)..L, endTermAt a L b u v x) -
         (∫ x in (0:ℝ)..L, endTermAt a L c u v x)| ≤
         B * (|b-c|/L) * endSize L u v := by
  obtain ⟨D,hD,hj⟩ := truncated_jet_compare h
  obtain ⟨E,hE,hr⟩ := end_rows_ratio h
  obtain ⟨C,hC,hp⟩ := end_poly hD
  refine ⟨C*(1+E),by positivity,?_⟩
  intro L b c hL hb hc u v hu
  have h₁ : 1 ≤ L := by linarith
  have h₀ := zero_le_one.trans h₁
  have hi (d : ℝ) := endTermAt_integrable a d h₀ hu.cont hu.mem
  rw [mul_assoc C]
  apply end_pair h₀ (by positivity) hu.mem_left hu.mem (hi b) (hi c)
  filter_upwards [hu.size,ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := L))] with x hx ht
  have hk {d : ℝ} (hd : |d| ≤ 1/2) : |truncated a (L+d) (stretch L d*x)| ≤ D := by
    simpa only [iteratedDeriv_zero] using
      (hj _ (show 1 ≤ L+d by linarith [(abs_le.mp hd).1]) 0 (by decide) _
        (mul_nonneg (stretch_pos h₁ hd).le ht.1.le)).1
  have hδ : E * (|b-c|/L) ≤ (1+E) * (|b-c|/L) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hx' := hr hL hb hc x (Ioc_subset_Icc_self ht)
  apply hp (stretch_ge h₁ hb) (stretch_le h₁ hb) (stretch_ge h₁ hc) (stretch_le h₁ hc)
    (hk hb) (hk hc) hx
  · rw [stretch_diff h₁]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  · simpa only [iteratedDeriv_zero] using (hx' 0 (by decide)).trans hδ
  · simpa only [iteratedDeriv_one] using (hx' 1 (by decide)).trans hδ

def endDist (L : ℝ) (u v w z : ℝ → ℝ) :=
  (Real.sqrt L + endNorm L v + endNorm L z) * (endNorm L (u-w) + endNorm L (v-z))

theorem lengthRate_mixed (h : Matching.Front a) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ {u v w z : ℝ → ℝ}, EndSlice L u v → EndSlice L w z →
        |lengthRate a L b u - lengthRate a L c w| ≤
          A * endDist L u v w z +
          (B * Real.exp (-(1/128)*L) * |b-c| + C * (|b-c|/L) * endSize L w z) := by
  obtain ⟨A,hA,ha⟩ := lengthRate_lip h
  obtain ⟨B,hB,hb'⟩ := truncated_speed_sharp h
  obtain ⟨C,hC,hc'⟩ := endTermAt_change h
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro L b c hL hb hc u v w z hu hw
  have hv := ha hL hb hu.cont hw.cont hu.mem hw.mem hu.diff hw.diff hu.right hw.right
    (hu.size.and hw.size)
  refine (abs_sub_le _ (lengthRate a L b w) _).trans (add_le_add hv ?_)
  rw [lengthRate,lengthRate,sub_sub_sub_cancel_right,neg_sub_neg,abs_sub_comm,
    driftEnd_integral a hL hb hw.cont hw.mem hw.diff hw.right,
    driftEnd_integral a hL hc hw.cont hw.mem hw.diff hw.right, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hb' hL hb hc) (hc' hL hb hc hw))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.endTermAt_change
#print axioms LengthGrowth.RotatingFront.Rows.Join.lengthRate_mixed

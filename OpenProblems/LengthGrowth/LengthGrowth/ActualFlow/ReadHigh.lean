import LengthGrowth.ActualFlow.ReadPair

/-! Recovering the second jet by differentiating the reconstructed slope.
At interior points the derivative is classical whenever a continuous
representative of the input is available. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

variable {L : ℝ} {f : H}

private theorem slope_formula {x : ℝ} (hx : x ∈ Icc 0 L) :
    readSlope L f x = (∫ y in (0:ℝ)..x, (f y).re) - readPrimitive f L := by
  rw [readSlope, min_eq_left hx.2, readPrimitive, max_eq_left hx.1]

private theorem slope_input (hL : 1 ≤ L) (f : H) :
    IntervalIntegrable (fun y => (f y).re) volume 0 L := by
  have hi := (interval_L2 (Lp.memLp f) le_rfl (zero_le_one.trans hL)).1
  exact intervalIntegrable_iff.mpr (intervalIntegrable_iff.mp hi).re

theorem readSlope_deriv {L : ℝ} {f : H} {u : ℝ → ℝ} (hu : Continuous u)
    (he : ∀ᵐ y ∂endMeasure L, u y = (f y).re) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (readSlope L f) (u x) x := by
  apply ((read_ftc hu x).sub_const (readPrimitive f L)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  rw [slope_formula (Ioo_subset_Icc_self hz)]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hz.1.le]
  exact EventuallyEq.symm (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hz.2.le) le_rfl) he)

theorem readSlope_ae {L : ℝ} (hL : 1 ≤ L) (f : H) :
    ∀ᵐ x ∂endMeasure L, HasDerivAt (readSlope L f) (f x).re x := by
  unfold endMeasure
  rw [← restrict_Ioo_eq_restrict_Ioc]
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [(slope_input hL f).ae_hasDerivAt_integral] with x hx h
  have hx' : x ∈ uIcc 0 L := by
    rw [uIcc_of_le (zero_le_one.trans hL)]
    exact Ioo_subset_Icc_self h
  apply ((hx hx' 0 left_mem_uIcc).sub_const (readPrimitive f L)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with z hz using slope_formula (Ioo_subset_Icc_self hz)

theorem readSlope_ac {L : ℝ} (hL : 1 ≤ L) (f : H) :
    AbsolutelyContinuousOnInterval (readSlope L f) 0 L := by
  have ha := (slope_input hL f).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at ha ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := ha ε hε
  refine ⟨δ, hδ, fun E hE hd => lt_of_eq_of_lt ?_ (h E hE hd)⟩
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hx,hy⟩ := hE.1 i hi
  rw [uIcc_of_le (zero_le_one.trans hL)] at hx hy
  rw [slope_formula hx, slope_formula hy, dist_sub_right]

#print axioms readSlope_deriv
#print axioms readSlope_ae
#print axioms readSlope_ac

end LengthGrowth.RotatingFront.Rows.Join

import LengthGrowth.ActualFlow.EndReduced

/-! Taking real parts of two successive Sobolev primitives with
opposite zero traces. No derivative of the chosen L² representatives
is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector


variable {L : ℝ} {p q : ℝ → ℂ}

theorem Segment.real_primitive (h : Segment L p q) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (p x).re - (p 0).re = ∫ y in (0:ℝ)..x, (q y).re := by
  obtain ⟨hi,he⟩ := h 0 x le_rfl hx.1 hx.2
  rw [← Complex.sub_re, he, intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_of_le hx.1]
  exact (integral_re ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mp hi)).symm

theorem Segment.right_real (h : Segment L p q) (hp : p L = 0)
    {f : H} (hf : ∀ᵐ y ∂endMeasure L, q y = f y) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (p x).re = (∫ y in (0:ℝ)..x, (f y).re) - (∫ y in (0:ℝ)..L, (f y).re) := by
  have hs {r : ℝ} (hr : r ∈ Icc 0 L) :
      (∫ y in (0:ℝ)..r, (f y).re) = (p r).re - (p 0).re := by
    rw [h.real_primitive hr,intervalIntegral.integral_of_le hr.1,
      intervalIntegral.integral_of_le hr.1]
    apply integral_congr_ae
    have sub : endMeasure r ≤ endMeasure L :=
      Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl
    filter_upwards [ae_mono sub hf] with y hy
    rw [hy]
  rw [hs hx,hs ⟨hx.1.trans hx.2,le_rfl⟩,hp,Complex.zero_re]
  ring

theorem Segment.left_real (h : Segment L p q) (hp : p 0 = 0)
    {f : ℝ → ℝ} (hf : ∀ y ∈ Icc 0 L, f y = (q y).re) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (p x).re = ∫ y in (0:ℝ)..x, f y := by
  have ht := h.real_primitive hx
  rw [hp,Complex.zero_re,sub_zero] at ht
  rw [ht]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  exact fun y hy => (hf y (Icc_subset_Icc_right hx.2 hy)).symm

theorem read_mem {f : ℝ → ℝ} (hf : Continuous f) (L : ℝ) :
    MemLp f 2 (endMeasure L) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    (((hf.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)

theorem read_ftc {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun s => ∫ y in (0:ℝ)..s, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Segment.left_real
#print axioms LengthGrowth.RotatingFront.Rows.Join.Segment.right_real

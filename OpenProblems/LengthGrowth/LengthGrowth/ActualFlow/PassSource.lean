import LengthGrowth.ActualFlow.ArcAddJet
import LengthGrowth.ActualFlow.PassVelocity
import LengthGrowth.ActualFlow.ScaleSource

/-! Recover the curvature operator from its linearization on a weak
slice. The fourth derivative is only used at an interior point of
differentiability of the third derivative. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {L b x : ℝ} {U : Fin 5 → ℝ → ℝ}

theorem ReadSlice.restore_expand_at (h : ReadSlice L U)
    (ha : Matching.Front a) (hl : 1 ≤ L+b) (hm : 0 < stretch L b)
    (hx : x ∈ Ioo 0 L) (hd : HasDerivAt (U 3) (U 4 x) x) :
    let s := stretch L b*x
    B (restore a L b (U 0)) s =
      linearized a.k (truncated a (L+b) - a.k) s +
      linearized a.k (physical (stretch L b) (U 0)) s +
      bNonlin a.k (excess a L b (U 0)) s := by
  let s := stretch L b*x
  have hk : ContDiff ℝ 4 a.k := contDiff_infty.mp a.smooth.1 4
  have ht : ContDiff ℝ 4 (truncated a (L+b)) :=
    contDiff_infty.mp (truncated_smooth a (L+b)) 4
  have hf : ContDiff ℝ 4 (truncated a (L+b) - a.k) := ht.sub hk
  have hc : B (restore a L b (U 0)) s =
      B a.k s + linearized a.k (excess a L b (U 0)) s +
      bNonlin a.k (excess a L b (U 0)) s := by
    obtain ⟨d1,d2,d4⟩ := h.physical_four_split hx hd hm hk hf
    have he := velocity_expand_one (hk.of_le (by norm_num)) (h.excess_one a b)
      (excess_origin a hl h.boundary.1) s
    unfold restore B linearized bNonlin localQuadratic
    rw [he]
    unfold excess s
    rw [d4,d2,d1]
    simp only [Pi.add_apply]
    ring
  have hh : linearized a.k (excess a L b (U 0)) s =
      linearized a.k (truncated a (L+b) - a.k) s +
      linearized a.k (physical (stretch L b) (U 0)) s := by
    obtain ⟨d1,d2,d4⟩ := h.physical_four_add hx hd hm hf
    unfold excess linearized s
    rw [variation_add_one a (hf.of_le (by norm_num)) (h.physical_one b),d4,d2,d1]
    simp only [Pi.add_apply]
    ring
  dsimp only
  rw [hc,hh,ha.stationary,Pi.zero_apply,zero_add]

theorem ReadSlice.source_ae (h : ReadSlice L U)
    (ha : Matching.Front a) (hl : 1 ≤ L+b) (hm : 0 < stretch L b) :
    ∀ᵐ x ∂endMeasure L,
                        let s := stretch L b*x
                        let g := driftEnd a L b (U 0)
                        referenceOp a L (U 0) x + scaleSource a L b (U 0) x =
                          B (restore a L b (U 0)) s + g * rate (L+b) 1 (4*s) * (a.k s - 1) +
                          endRate L b a.w g x * deriv (U 0) x := by
  have hi : ∀ᵐ x ∂endMeasure L, x ∈ Ioo 0 L := by
    rw [endMeasure, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,h.d₃] with x hx hd
  dsimp only [scaleSource,scaleGap]
  rw [h.restore_expand_at ha hl hm hx hd]
  ring

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadSlice.source_ae

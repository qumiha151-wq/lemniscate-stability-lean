import LengthGrowth.ActualFlow.RowsInverse
import LengthGrowth.ActualFlow.RowsPerturbation
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 950000

structure Bounds (z : ℂ) (S : H →L[ℂ] D) (C : ℝ) : Prop where
  full : ‖S‖ ≤ C
  zero : (1+‖z‖)*‖(coordL 0).comp S‖ ≤ C
  two : ∀ (T : D →L[ℂ] H) (M : ℝ), 0 ≤ M → (∀ d : D, ‖T d‖ ≤ M * lower d) →
    scale z * ‖T.comp S‖ ≤ C * M

theorem norm_transfer {S R : H →L[ℂ] D} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ T : D →L[ℂ] H, ‖T.comp S‖ ≤ c * ‖T.comp R‖) : ‖S‖ ≤ c * ‖R‖ := by
  apply S.opNorm_le_bound (by positivity)
  intro f
  change ‖(S f).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he : ‖(coordL i).comp R‖ ≤ ‖R‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
      fun x => (coord_norm (R x) i).trans (R.le_opNorm x)
  exact (((coordL i).comp S).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right ((ht _).trans (mul_le_mul_of_nonneg_left he hc)) (norm_nonneg _))

theorem Bounds.transfer {S R : H →L[ℂ] D} {c C L : ℝ} {z : ℂ}
    (h : Bounds z R C) (hc : 0 ≤ c) (hl : c*C ≤ L)
    (ht : ∀ T : D →L[ℂ] H, ‖T.comp S‖ ≤ c * ‖T.comp R‖) : Bounds z S L := by
  refine ⟨(norm_transfer hc ht).trans ((mul_le_mul_of_nonneg_left h.full hc).trans hl),?_,?_⟩
  · linarith only [hl,mul_le_mul_of_nonneg_left h.zero hc,
      mul_le_mul_of_nonneg_left (ht (coordL 0)) (show 0 ≤ 1+‖z‖ by positivity)]
  · intro T M hM hb
    linarith only [mul_le_mul_of_nonneg_right hl hM,mul_le_mul_of_nonneg_left (h.two T M hM hb) hc,
      mul_le_mul_of_nonneg_left (ht T) (zero_le_one.trans (scale_ge z))]

theorem far_resolvent {z : ℂ} (hz : -(1/4) ≤ z.re) {w : ℝ} (hw : |w| ≤ 1/8) :
    ∃ S : H →L[ℂ] D, Inverts (pencil (farL w) z) S ∧ Bounds z S 300 := by
  obtain ⟨R,⟨hr,hl⟩,hn,hd,he⟩ := base_inverse hz
  have hR : Bounds z R 60 := by
    refine ⟨hn,?_,?_⟩
    · exact (scaled_op ((coordL 0).comp R) (by positivity : 0 < 1+‖z‖) (by norm_num : (0:ℝ) ≤ 10)
        (fun f => (he f).1)).trans (by norm_num)
    · intro T M hM hT
      exact (composition_bound (K:=T) (R:=R) (z:=z) hM hT (fun f => (he f).2)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) hM)
  obtain ⟨S,sr,sl,ht⟩ := far_inverse R hr hl hd hw
  exact ⟨S,⟨sr,sl⟩,hR.transfer (c:=80/19) (by norm_num) (by norm_num) ht⟩

theorem small_error {z : ℂ} {w : ℝ} {K : D →L[ℂ] H} {S : H →L[ℂ] D}
    (hi : Inverts (pencil (farL w) z) S) (hb : Bounds z S 300) (he : ‖K.comp S‖ ≤ 1/2) :
    ∃ R : H →L[ℂ] D, Inverts (pencil (farL w + K) z) R ∧ Bounds z R 600 := by
  obtain ⟨R,hr,hl,ht⟩ := perturbed_inverse S K hi.1 hi.2 he
  exact ⟨R,⟨hr,hl⟩,hb.transfer (c:=2) (by norm_num) (by norm_num) ht⟩

theorem uniform_small {z : ℂ} (hz : -(1/4) ≤ z.re) {w : ℝ} (hw : |w| ≤ 1/8)
    {K : D →L[ℂ] H} (hK : ‖K‖ ≤ 1/600) :
    ∃ R : H →L[ℂ] D, Inverts (pencil (farL w + K) z) R ∧ Bounds z R 600 := by
  obtain ⟨S,hi,hb⟩ := far_resolvent hz hw
  apply small_error hi hb
  exact (K.opNorm_comp_le S).trans
    ((mul_le_mul hK hb.full (norm_nonneg S) (by norm_num)).trans (by norm_num))

theorem high_frequency {K : D →L[ℂ] H} (hK : OrderTwo K) {w : ℝ} (hw : |w| ≤ 1/8) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ z : ℂ, -(1/4) ≤ z.re → r ≤ ‖z‖ →
      ∃ R : H →L[ℂ] D, Inverts (pencil (farL w + K) z) R ∧ Bounds z R 600 := by
  obtain ⟨M,hM,ht⟩ := hK
  refine ⟨(600*M)^2,sq_nonneg _,fun z hz hn => ?_⟩
  obtain ⟨S,hi,hb⟩ := far_resolvent hz hw
  apply small_error hi hb
  have ha := scale_ge z
  have hs : 600*M ≤ scale z := by
    apply le_of_sq_le_sq _ (zero_le_one.trans ha)
    rw [scale_sq]
    linarith
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ha)
  linarith only [hs,hb.two K M hM ht]

open Matching Quarter

theorem exists_high_frequency :
    ∃ (a : Profile) (K : D →L[ℂ] H), Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ Realization a K ∧
      ∃ r : ℝ, 0 ≤ r ∧ ∀ z : ℂ, -(1/4) ≤ z.re → r ≤ ‖z‖ →
        ∃ R : H →L[ℂ] D, Inverts (pencil (farL a.w + K) z) R ∧ Bounds z R 600 := by
  obtain ⟨a,K,h,lo,hi,eq,_,_,hK⟩ := exists_compact_perturbation
  exact ⟨a,K,h,lo,hi,eq,hK,high_frequency hK.bound (by rw [abs_of_pos lo]; exact hi.le)⟩

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.exists_high_frequency

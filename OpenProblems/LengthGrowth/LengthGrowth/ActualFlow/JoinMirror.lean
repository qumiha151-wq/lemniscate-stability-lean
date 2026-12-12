import LengthGrowth.ActualFlow.RowsExtension
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Reflection in the moving midpoint of a finite interval.
Zero extension to the full line makes reflection an isometry before restriction. -/

noncomputable section
open MeasureTheory Set Filter

namespace LengthGrowth.RotatingFront.Rows.Join

private abbrev Full := Lp ℂ 2 (volume : Measure ℝ)

private def cut (f : Full) : H := ((Lp.memLp f).restrict (Ioi 0)).toLp _

private theorem cut_ae (f : Full) : ⇑(cut f) =ᵐ[half] ⇑f := MemLp.coeFn_toLp _

private theorem cut_bound (f : Full) : ‖cut f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (cut_ae f), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).2.ne (eLpNorm_restrict_le _ _ _ _)

private def restrictLine : Full →L[ℂ] H :=
  let A : Full →ₗ[ℂ] H := {
    toFun := cut
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [cut_ae (f+g), cut_ae f, cut_ae g,
        ae_restrict_of_ae (Lp.coeFn_add f g), Lp.coeFn_add (cut f) (cut g)] with x ha hf hg hs he
      rw [ha, hs, he, Pi.add_apply, Pi.add_apply, hf, hg]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [cut_ae (c • f), cut_ae f, ae_restrict_of_ae (Lp.coeFn_smul c f),
        Lp.coeFn_smul c (cut f)] with x ha hf hs he
      rw [ha, hs, RingHom.id_apply, he, Pi.smul_apply, Pi.smul_apply, hf] }
  A.mkContinuous 1 (fun f => by rw [one_mul]; exact cut_bound f)

private def reflectLine (L : ℝ) : Full →ₗᵢ[ℂ] Full :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => L-x) (Measure.measurePreserving_sub_left volume L)

private theorem reflectLine_cont (f : Full) : Continuous (fun L => reflectLine L f) := by
  let g : C(ℝ, C(ℝ, ℝ)) :=
    ContinuousMap.curry ⟨fun p : ℝ × ℝ => p.1-p.2, continuous_fst.sub continuous_snd⟩
  have hg : ∀ L, MeasurePreserving (g L) (volume : Measure ℝ) volume :=
    fun L => Measure.measurePreserving_sub_left volume L
  exact (continuous_const (y := f)).compMeasurePreservingLp g.continuous hg (by norm_num)

/-- Reflect within the moving interval and set the rest of the half-line to zero. -/
def mirror (L : ℝ) : H →L[ℂ] H :=
  restrictLine.comp ((reflectLine L).toContinuousLinearMap.comp
    (zeroExtension ℂ).toContinuousLinearMap)

theorem mirror_ae (L : ℝ) (f : H) :
    ⇑(mirror L f) =ᵐ[half] fun x => if x < L then f (L-x) else 0 := by
  let Z := zeroExtension ℂ
  have hz : ⇑(Z f) =ᵐ[volume] (Ioi (0:ℝ)).indicator ⇑f :=
    ((memLp_indicator_iff_restrict measurableSet_Ioi).mpr (Lp.memLp f)).coeFn_toLp
  have hp := Measure.measurePreserving_sub_left (volume : Measure ℝ) L
  refine (cut_ae (reflectLine L (Z f))).trans (ae_restrict_of_ae ?_)
  refine (Lp.coeFn_compMeasurePreserving (Z f) hp).trans ?_
  filter_upwards [hp.quasiMeasurePreserving.ae hz] with x hx
  simpa [Function.comp_def, Set.indicator, sub_pos] using hx

theorem mirror_bound (L : ℝ) : ‖mirror L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  refine (cut_bound (reflectLine L (zeroExtension ℂ f))).trans_eq ?_
  rw [(reflectLine L).norm_map, (zeroExtension ℂ).norm_map]

theorem mirror_continuous (f : H) : Continuous (fun L => mirror L f) :=
  restrictLine.continuous.comp (reflectLine_cont (zeroExtension ℂ f))

/-- Reflection carries half-line almost-everywhere identities to the interior
of the moving interval. -/
theorem mirror_eventually (L : ℝ) {P : ℝ → Prop} (h : ∀ᵐ x ∂half, P x) :
    ∀ᵐ x ∂half, x < L → P (L-x) := by
  have hp := Measure.measurePreserving_sub_left (volume : Measure ℝ) L
  have h' := (ae_restrict_iff' measurableSet_Ioi).mp h
  apply ae_restrict_of_ae
  filter_upwards [hp.quasiMeasurePreserving.ae h'] with x hx
  exact fun hL => hx (sub_pos.mpr hL)

theorem mirror_twice (L : ℝ) (f : H) :
    ⇑(mirror L (mirror L f)) =ᵐ[half] fun x => if x < L then f x else 0 := by
  filter_upwards [mirror_ae L (mirror L f), mirror_eventually L (mirror_ae L f), half_pos]
    with x hx hy hp
  rw [hx]
  by_cases h : x < L
  · rw [if_pos h, hy h, if_pos (sub_lt_self L hp), sub_sub_cancel, if_pos h]
  · rw [if_neg h, if_neg h]

end LengthGrowth.RotatingFront.Rows.Join

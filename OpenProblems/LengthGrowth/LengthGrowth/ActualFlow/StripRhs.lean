import LengthGrowth.ActualFlow.StripBase
import LengthGrowth.ActualFlow.StripDeriv

/-! Continuous representatives of the spatial jet and the right-hand
side. Retaining the first two columns makes the nonlocal drift identical
to that of the weak flow, including its endpoint correction. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

def stripField (W : ℝ → Fin 5 → ℝ → ℝ) (t : ℝ) (i : Fin 5) (z : ℝ) : ℝ :=
  if i.val ≤ 1 then W t i z else stripJet (fun r => W r 0) i.val t z

def stripRhs (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (t z : ℝ) : ℝ :=
  fixedRhs (l t) (stripField W t) z

namespace UnitFlow
variable {a T R ω : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable (h : UnitFlow R ω l W Q)
include h

theorem strip_field_eq {t : ℝ} (ht : 0 ≤ t) (i : Fin 5) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    stripField W t i z = stripJet (fun r => W r 0) i.val t z := by
  fin_cases i
  · exact (congrFun (congrFun (stripJet_zero (fun r => W r 0)) t) z).symm
  · change W t 1 z = iteratedDerivWithin 1 (W t 0) (Icc (0:ℝ) 1) z
    rw [iteratedDerivWithin_one]
    exact ((h.mode_slope ht z).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one z hz)).symm
  · rfl
  · rfl
  · rfl

theorem strip_rhs_cont (_ha : 0 < a) (_ht : a ≤ T)
    (hw : Strip a T 4 true false (fun t => W t 0)) :
    ContinuousOn (Function.uncurry (stripRhs l W)) (Icc a T ×ˢ Icc (0:ℝ) 1) := by
  let D := Icc a T ×ˢ Icc (0:ℝ) 1
  have hl : ContinuousOn (fun p : ℝ × ℝ => (l p.1)⁻¹) D :=
    ((h.length.comp continuous_fst).inv₀ fun p =>
      (zero_lt_one.trans_le (h.lower p.1)).ne').continuousOn
  have hk : ContinuousOn (fun p : ℝ × ℝ => W p.1 0 p.2) D := h.weak.c₀.continuousOn
  have hp : ContinuousOn (fun p : ℝ × ℝ => (l p.1)⁻¹ * W p.1 1 p.2) D :=
    hl.mul h.weak.c₁.continuousOn
  have hq := (hl.pow 2).mul (hw.jet (m := 2) (by decide)).base.cont
  have hr := (hl.pow 4).neg.mul (hw.jet (m := 4) (by decide)).base.cont
  have hd : Continuous (fun p : ℝ × ℝ => fixedDrift (l p.1) (W p.1) 1) :=
    h.drift_cont.comp (continuous_fst.prodMk continuous_const)
  have ha : ContinuousOn (fun p : ℝ × ℝ =>
      fixedDrift (l p.1) (W p.1) p.2 - p.2*fixedDrift (l p.1) (W p.1) 1) D :=
    (h.drift_cont.sub (continuous_snd.mul hd)).continuousOn
  have hc (c : ℝ) : ContinuousOn (fun _ : ℝ × ℝ => c) D := continuousOn_const
  exact hr.add (((((((hc (-(5/2))).mul (hk.pow 2)).mul hq).sub
    (((hc 3).mul hk).mul (hp.pow 2))).sub
    ((hc (1/2)).mul (hk.pow 5))).add ((hc (1/2)).mul hk)).add (ha.mul hp))

theorem strip_field_ae (ha : 0 < a) (hw : Strip a T 4 true false (fun t => W t 0)) :
    ∀ᵐ t ∂volume.restrict (Ioc a T), ∀ᵐ z ∂endMeasure 1, ∀ i : Fin 5,
      W t i z = stripField W t i z := by
  have hm : volume.restrict (Ioc a T) ≤ half :=
    Measure.restrict_mono (fun _ hx => ha.trans hx.1) le_rfl
  have hz : ∀ᵐ z ∂endMeasure 1, z ∈ Ioo (0:ℝ) 1 := by
    rw [endMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_mono hm h.weak.space,ae_restrict_mem measurableSet_Ioc] with t hs ht
  rw [show lengthAt 1 0 t = 1 by simp [lengthAt]] at hs
  filter_upwards [hs.identify,hz] with z he hx
  have hc := (hw.contDiff (Ioc_subset_Icc_self ht)).contDiffAt (Icc_mem_nhds hx.1 hx.2)
  intro i
  rw [he i,h.strip_field_eq (ha.trans ht.1).le i (Ioo_subset_Icc_self hx),stripJet]
  exact (iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
    (hc.of_le (by exact_mod_cast (show i.val ≤ 4 by omega))) (Ioo_subset_Icc_self hx)).symm

theorem strip_rhs_eq (ha : 0 < a) (_ht : a ≤ T)
    (hw : Strip a T 4 true false (fun t => W t 0)) :
    ∀ᵐ t ∂volume.restrict (Ioc a T), Q t =ᵐ[endMeasure 1] stripRhs l W t := by
  have hm : volume.restrict (Ioc a T) ≤ half :=
    Measure.restrict_mono (fun _ hx => ha.trans hx.1) le_rfl
  filter_upwards [ae_mono hm h.pde,h.strip_field_ae ha hw] with t hp hs
  filter_upwards [hp,hs] with z he hj
  rw [he,stripRhs,fixedRhs,fixedRhs,fixedLower,fixedLower,hj 4,hj 2]
  rfl

#print axioms strip_field_eq
#print axioms strip_rhs_cont
#print axioms strip_field_ae
#print axioms strip_rhs_eq

end UnitFlow
end LengthGrowth.RotatingFront.Rows.Join

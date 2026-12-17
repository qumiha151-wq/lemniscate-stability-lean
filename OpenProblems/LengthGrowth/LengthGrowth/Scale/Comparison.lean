import LengthGrowth.Scale.Radii
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Space-time integration and the contraction for a localized energy. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

abbrev Joint {E : Type*} [TopologicalSpace E] (f : ℝ → ℝ → E) :=
  Continuous (fun z : ℝ × ℝ => f z.1 z.2)

section
variable {E : Type*} [NormedAddCommGroup E]

theorem right {f : ℝ → ℝ → E} (h : Joint f) (t : ℝ) : Continuous (f t) :=
  h.comp (continuous_const.prodMk continuous_id)

theorem left {f : ℝ → ℝ → E} (h : Joint f) (s : ℝ) : Continuous (fun t => f t s) :=
  h.comp (continuous_id.prodMk continuous_const)

variable [NormedSpace ℝ E]

theorem rectangle {f : ℝ → ℝ → E} (hf : Joint f) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem c_int {X : Type*} [TopologicalSpace X] {f : X → ℝ → E}
    (h : Continuous (Function.uncurry f)) (a b : ℝ) :
    Continuous (fun x => ∫ s in a..b, f x s) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h a b

theorem c_joint {f : ℝ → ℝ → ℝ → E}
    (h : Continuous (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)) (a b : ℝ) :
    Joint (fun t r => ∫ s in a..b, f t r s) :=
  c_int (f:=fun z : ℝ × ℝ => f z.1 z.2) h a b
end

theorem c_layer {f : ℝ → ℝ → ℝ} (hf : Joint f) (b R : ℝ) :
    Continuous (fun t => layer b R (f t)) :=
  c_int (f:=fun t u => f t (finer b R u))
    (hf.comp (continuous_fst.prodMk ((finer_cont b R).comp continuous_snd))) 0 1

theorem layer_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (b R : ℝ) :
    layer b R (fun r => f r + g r) = layer b R f + layer b R g :=
  intervalIntegral.integral_add ((hf.comp (finer_cont b R)).intervalIntegrable ..)
    ((hg.comp (finer_cont b R)).intervalIntegrable ..)

theorem layer_swap {f : ℝ → ℝ → ℝ} (hf : Joint f) {t : ℝ} (ht : 0 ≤ t) (b R : ℝ) :
    (∫ s in (0:ℝ)..t, layer b R (f s)) =
      layer b R (fun r => ∫ s in (0:ℝ)..t, f s r) :=
  rectangle (f:=fun s u => f s (finer b R u))
    (hf.comp (continuous_fst.prodMk ((finer_cont b R).comp continuous_snd))) ht zero_le_one

theorem integrate_upper {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (cf : ContinuousOn f (Icc a b))
    (cg : Continuous g)
    (h : ∀ s ∈ Ioo a b, ∃ z : ℝ, HasDerivAt f z s ∧ z ≤ g s) :
    f b - f a ≤ ∫ s in a..b, g s := by
  let H : ℝ → ℝ := fun t => ∫ s in a..t, g s
  have hd (t : ℝ) : HasDerivAt H (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable ..)
      (cg.stronglyMeasurableAtFilter ..) cg.continuousAt
  have w : AntitoneOn (fun t => f t - H t) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (cf.sub (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn)
    · rw [interior_Icc]
      intro s hs
      obtain ⟨z,d,_⟩ := h s hs
      exact (d.sub (hd s)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨z,d,l⟩ := h s hs
      rw [(d.sub (hd s)).deriv]
      exact sub_nonpos.mpr l
  have k := w (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [H, intervalIntegral.integral_same] at k
  linarith only [k]

end

section

open Real MeasureTheory
open scoped Interval

/-- Terminal localized energy plus the accumulated localized dissipation.
The radius argument is last. -/
def account (E D : ℝ → ℝ → ℝ) (t R : ℝ) :=
  E t R + ∫ s in (0:ℝ)..t, D s R

theorem account_c {E D : ℝ → ℝ → ℝ} (e : Joint E) (d : Joint D) (t : ℝ) :
    Continuous (account E D t) :=
  (right e t).add (c_int (f:=fun R s => D s R)
    (d.comp (continuous_snd.prodMk continuous_fst)) 0 t)

def expense (b C R : ℝ) (P : ℝ → ℝ) := C * (layer b R P - P R) - P R

theorem expense_sum {E D : ℝ → ℝ → ℝ} (e : Joint E) (d : Joint D)
    {t : ℝ} (ht : 0 ≤ t) (b C R : ℝ) :
    expense b C R (account E D t) =
      expense b C R (E t) + ∫ s in (0:ℝ)..t, expense b C R (D s) := by
  have l := left d R
  have c := c_layer d b R
  have m := c_int (f:=fun R s => D s R)
    (d.comp (continuous_snd.prodMk continuous_fst)) 0 t
  have cm : Continuous (fun s => C * (layer b R (D s) - D s R)) := (c.sub l).const_mul _
  unfold expense account
  rw [layer_add (right e t) m,intervalIntegral.integral_sub
    (cm.intervalIntegrable ..) (l.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (c.intervalIntegrable ..) (l.intervalIntegrable ..),
    layer_swap d ht]
  ring

/-- A pair of integrated inequalities, one on a slice and one for the
time derivative of the same quantity. -/
structure Comparison (b C R₀ E₀ S : ℝ) (E D J : ℝ → ℝ → ℝ) : Prop where
  start : 0 < R₀
  energy : 0 ≤ E₀
  ce : Joint E
  cd : Joint D
  nnE : ∀ t ∈ Icc 0 S, ∀ R, 0 ≤ R → 0 ≤ E t R
  nnD : ∀ t ∈ Icc 0 S, ∀ R, 0 ≤ R → 0 ≤ D t R
  cap : ∀ t ∈ Icc 0 S, ∀ R, 0 ≤ R → account E D t R ≤ E₀
  vanish : ∀ R, R₀ ≤ R → J 0 R ≤ 0
  cj : ∀ R, R₀ ≤ R → ContinuousOn (fun t => J t R) (Icc 0 S)
  lower : ∀ t ∈ Icc 0 S, ∀ R, R₀ ≤ R → 0 ≤ J t R + expense b C R (E t)
  upper : ∀ t ∈ Ioo 0 S, ∀ R, R₀ ≤ R → ∃ z : ℝ,
    HasDerivAt (fun s => J s R) z t ∧ z ≤ expense b C R (D t)

namespace Comparison
variable {E D J : ℝ → ℝ → ℝ} {b C R₀ E₀ S : ℝ} (h : Comparison b C R₀ E₀ S E D J)
include h

theorem closure {t : ℝ} (ht : t ∈ Icc 0 S) (R : ℝ) (hr : R₀ ≤ R) :
    account E D t R ≤ C * (layer b R (account E D t) - account E D t R) := by
  have cg : Continuous fun s => expense b C R (D s) :=
    (((c_layer h.cd b R).sub (left h.cd R)).const_mul _).sub (left h.cd R)
  have q := integrate_upper ht.1 ((h.cj R hr).mono (Icc_subset_Icc_right ht.2)) cg
    (fun s hs => h.upper s ⟨hs.1,hs.2.trans_le ht.2⟩ R hr)
  apply sub_nonneg.mp
  change 0 ≤ expense b C R (account E D t)
  rw [expense_sum h.ce h.cd ht.1]
  linarith only [h.lower t ht R hr,h.vanish R hr,q]

variable {p : ℝ} (hb : 0 < b) (b1 : b ≤ 1) (hc : 0 ≤ C)
    (hp : 0 < p) (small : 4*p < 1) (good : C * cost b p < 1+C)
include hb b1 hc hp small good

theorem power {t : ℝ} (ht : t ∈ Icc 0 S) {R : ℝ} (hr : 0 ≤ R) :
    R^p * account E D t R ≤ R₀^p * E₀ :=
  record (account_c h.ce h.cd t) hb b1 hc hp small good h.start h.energy
    (h.cap t ht) (h.closure ht) hr

theorem split {t : ℝ} (ht : t ∈ Icc 0 S) {R : ℝ} (hr : 0 < R) :
    layer b R (E t) + (∫ s in (0:ℝ)..t, layer b R (D s)) ≤
      cost b p * (R₀^p * E₀) * R^(-p) := by
  have a := layer_integral (account_c h.ce h.cd t) hb b1 hr small
    (fun _ hs => h.power hb b1 hc hp small good ht hs.1.le)
  rw [layer_swap h.cd ht.1,← layer_add (right h.ce t) (c_int (f:=fun R s => D s R)
    (h.cd.comp (continuous_snd.prodMk continuous_fst)) 0 t)]
  exact a
end Comparison

end

end LengthGrowth.Scale

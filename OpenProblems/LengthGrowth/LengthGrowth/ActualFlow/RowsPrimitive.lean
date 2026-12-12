import LengthGrowth.ActualFlow.RowsTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Canonical traces for pairs of complex half-line L² functions. The additive
constant is recovered from the average over the first unit interval, so the
construction is continuous on all pairs, even before imposing the FTC. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows

abbrev half : Measure ℝ := volume.restrict (Ioi (0:ℝ))
abbrev H := Lp ℂ 2 half

def prim (g : H) (s : ℝ) : ℂ := ∫ x in (0:ℝ)..s, g x
def start (f g : H) : ℂ := ∫ x in (0:ℝ)..1, f x - prim g x
def rep (f g : H) (s : ℝ) : ℂ := start f g + prim g s

private theorem on_segment {f g : ℝ → ℂ} (h : f =ᵐ[half] g) {s : ℝ} (hs : 0 ≤ s) :
    f =ᵐ[volume.restrict (uIoc 0 s)] g := by
  rw [uIoc_of_le hs]
  exact ae_mono (Measure.restrict_mono (fun _ hx => hx.1) le_rfl) h

private theorem segment (g : H) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable g volume s t := (interval_L2 (Lp.memLp g) hs hst).1

theorem prim_bound (g : H) (s : ℝ) (hs : 0 ≤ s) :
    ‖prim g s‖ ≤ Real.sqrt s * ‖g‖ := by
  simpa only [prim, sub_zero, Lp.toLp_coeFn] using (interval_L2 (Lp.memLp g) le_rfl hs).2

private theorem prim_int (g : H) : IntervalIntegrable (prim g) volume 0 1 := by
  have hc : ContinuousOn (prim g) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval' (segment g le_rfl zero_le_one)
      left_mem_uIcc
  exact hc.intervalIntegrable

private theorem start_eq (f g : H) :
    start f g = prim f 1 - ∫ x in (0:ℝ)..1, prim g x :=
  intervalIntegral.integral_sub (segment f le_rfl zero_le_one) (prim_int g)

theorem rep_ftc (f g : H) :
    ∀ s t, 0 ≤ s → s ≤ t → rep f g t - rep f g s = ∫ r in s..t, g r := by
  intro s t hs hst
  rw [rep, rep, add_sub_add_left_eq_sub, prim, prim,
    ← intervalIntegral.integral_add_adjacent_intervals (segment g le_rfl hs)
      (segment g hs hst)]
  abel

private theorem prim_add (g g' : H) (s : ℝ) (hs : 0 ≤ s) :
    prim (g + g') s = prim g s + prim g' s := by
  unfold prim
  rw [intervalIntegral.integral_congr_ae_restrict (on_segment (Lp.coeFn_add g g') hs)]
  exact intervalIntegral.integral_add (segment g le_rfl hs) (segment g' le_rfl hs)

private theorem prim_smul (c : ℂ) (g : H) (s : ℝ) (hs : 0 ≤ s) :
    prim (c • g) s = c * prim g s := by
  unfold prim
  rw [intervalIntegral.integral_congr_ae_restrict (on_segment (Lp.coeFn_smul c g) hs)]
  exact intervalIntegral.integral_const_mul c g

theorem rep_add (f g f' g' : H) (s : ℝ) (hs : 0 ≤ s) :
    rep (f + f') (g + g') s = rep f g s + rep f' g' s := by
  have h : EqOn (prim (g + g')) (fun r => prim g r + prim g' r) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun r hr => prim_add g g' r hr.1
  simp only [rep, start_eq]
  rw [prim_add g g' s hs, prim_add f f' 1 zero_le_one, intervalIntegral.integral_congr h,
    intervalIntegral.integral_add (prim_int g) (prim_int g')]
  abel

theorem rep_smul (c : ℂ) (f g : H) (s : ℝ) (hs : 0 ≤ s) :
    rep (c • f) (c • g) s = c * rep f g s := by
  have h : EqOn (prim (c • g)) (fun r => c * prim g r) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact fun r hr => prim_smul c g r hr.1
  simp only [rep, start_eq]
  rw [prim_smul c g s hs, prim_smul c f 1 zero_le_one, intervalIntegral.integral_congr h,
    intervalIntegral.integral_const_mul]
  ring

theorem start_bound (f g : H) : ‖start f g‖ ≤ ‖f‖ + ‖g‖ := by
  have h : ‖∫ x in (0:ℝ)..1, prim g x‖ ≤ ‖g‖ * |(1:ℝ) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le zero_le_one]
    intro r hr
    exact (prim_bound g r hr.1.le).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr hr.2))
  rw [start_eq]
  apply (norm_sub_le _ _).trans
  exact add_le_add (by simpa using prim_bound f 1 zero_le_one) (by simpa using h)

theorem rep_cont (s : ℝ) (hs : 0 ≤ s) : Continuous (fun z : H × H => rep z.1 z.2 s) := by
  let L : H × H →ₗ[ℂ] ℂ :=
    { toFun := fun z => rep z.1 z.2 s
      map_add' := fun z w => rep_add z.1 z.2 w.1 w.2 s hs
      map_smul' := fun c z => rep_smul c z.1 z.2 s hs }
  have bound (z : H × H) : ‖L z‖ ≤ (2 + Real.sqrt s) * ‖z‖ := by
    change ‖start z.1 z.2 + prim z.2 s‖ ≤ _
    apply (norm_add_le _ _).trans
    apply (add_le_add (start_bound z.1 z.2) (prim_bound z.2 s hs)).trans
    rw [add_mul, two_mul]
    exact add_le_add (add_le_add (norm_fst_le z) (norm_snd_le z))
      (mul_le_mul_of_nonneg_left (norm_snd_le z) (Real.sqrt_nonneg _))
  exact (L.mkContinuous _ bound).continuous

/-- Agreement holds pointwise up to and including zero, even though the L²
classes only contain almost-everywhere information on the open half-line. -/
theorem rep_eq (f g : H) {u v : ℝ → ℂ} (hu : u =ᵐ[half] f) (hv : v =ᵐ[half] g)
    (ftc : ∀ s t, 0 ≤ s → s ≤ t → u t - u s = ∫ r in s..t, v r)
    (s : ℝ) (hs : 0 ≤ s) : rep f g s = u s := by
  have he (r : ℝ) (hr : 0 ≤ r) : u r - u 0 = prim g r :=
    (ftc 0 r le_rfl hr).trans (intervalIntegral.integral_congr_ae_restrict (on_segment hv hr))
  have hc : start f g = u 0 := by
    have ht : (fun x => f x - prim g x) =ᵐ[volume.restrict (uIoc (0:ℝ) 1)] fun _ => u 0 := by
      filter_upwards [on_segment hu (show (0:ℝ) ≤ 1 by norm_num),
        ae_restrict_mem measurableSet_uIoc] with x hx hmem
      rw [uIoc_of_le zero_le_one] at hmem
      rw [← hx, ← he x hmem.1.le]
      abel
    rw [start, intervalIntegral.integral_congr_ae_restrict ht, intervalIntegral.integral_const]
    simp
  rw [rep, hc, ← he s hs]
  abel

#print axioms rep_add
#print axioms rep_smul
#print axioms rep_cont
#print axioms rep_ftc
#print axioms rep_eq

end LengthGrowth.RotatingFront.Rows

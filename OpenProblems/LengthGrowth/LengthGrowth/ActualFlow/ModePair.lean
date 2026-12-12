import LengthGrowth.ActualFlow.PassOutcome

/-! Scalar testing against bounded spatial functions. The bounds use
only the time integrals already present in UnitFlow. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

def modePair (u v : ℝ → ℝ) := ∫ z in Ioc (0:ℝ) 1, u z * v z

theorem modePair_bound (hu : MemLp u 2 (endMeasure 1)) (hv : Continuous v)
    (hh : ∀ z, |v z| ≤ 1) :
    |modePair u v| ≤ endNorm 1 u := by
  have hi := hu.integrable_mul (read_mem hv 1)
  have hc := read_mem (continuous_const (y := (1:ℝ))) 1
  have hb := end_integral_bound (F := fun z => u z*v z) zero_le_one
    hi.aestronglyMeasurable hu.abs hc (Eventually.of_forall fun z => by
      simp only [one_mul,mul_one,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hh z))
  refine abs_integral_le_integral_abs.trans (hb.2.trans_eq ?_)
  simp only [endNorm,one_mul]
  rw [← intervalIntegral.integral_of_le (f := fun _ => (1:ℝ)^2) zero_le_one]
  simp

theorem modePair_cont (hf : Continuous (Function.uncurry f)) (hv : Continuous v) :
    Continuous (fun t => modePair (f t) v) := by
  have hh : Continuous (fun t => ∫ z in (0:ℝ)..1, f t z*v z) :=
    (moving_integral (f := fun t z => f t z*v z) (hf.mul (hv.comp continuous_snd))).comp
      (continuous_id'.prodMk continuous_const)
  simpa only [intervalIntegral.integral_of_le zero_le_one,modePair] using hh

theorem modePair_meas (hf : Measurable (Function.uncurry f)) (hv : Continuous v) :
    Measurable (fun t => modePair (f t) v) := by
  have hm : Measurable (Function.uncurry (fun t z => f t z*v z)) :=
    hf.mul (hv.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := endMeasure 1)).measurable

theorem modePair_square (hf : Measurable (Function.uncurry f))
    (hm : ∀ t, MemLp (f t) 2 (endMeasure 1))
    (hi : IntegrableOn (fun t => (endNorm 1 (f t))^2) (Ioc (0:ℝ) T))
    (hv : Continuous v) (hh : ∀ z, |v z| ≤ 1) :
    IntegrableOn (fun t => (modePair (f t) v)^2) (Ioc (0:ℝ) T) := by
  refine hi.mono' ((modePair_meas hf hv).pow_const 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (modePair_bound (hm t) hv hh) 2

theorem UnitFlow.mode_mem (h : UnitFlow R ω l W Q) (t : ℝ) :
    MemLp (Q t) 2 (endMeasure 1) := by
  simpa only [lengthAt,zero_mul,add_zero] using h.weak.mem t

theorem UnitFlow.value_mem (h : UnitFlow R ω l W Q) (t : ℝ) :
    MemLp (W t 0) 2 (endMeasure 1) := read_mem (h.weak.c₀.uncurry_left t) 1

theorem UnitFlow.mode_square (h : UnitFlow R ω l W Q) (ht : 0 < T)
    (hv : Continuous v) (hh : ∀ z, |v z| ≤ 1) :
    IntegrableOn (fun t => (modePair (Q t) v)^2) (Ioc (0:ℝ) T) :=
  modePair_square h.weak.time h.mode_mem (h.time T ht) hv hh

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_square

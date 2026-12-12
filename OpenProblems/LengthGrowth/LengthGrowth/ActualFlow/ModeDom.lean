import LengthGrowth.ActualFlow.ModePair
import LengthGrowth.ActualFlow.ModeTest
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Compactly supported time tests against bounded spatial probes. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω₀ : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

open scoped ContDiff

variable {φ ψ : ℝ → ℝ}

theorem modeDom (hf : Measurable (Function.uncurry f))
    (hi : ∀ T : ℝ, 0 < T → IntegrableOn (fun t => (endNorm 1 (f t))^2) (Ioc (0:ℝ) T))
    (hφ : Continuous φ) (kφ : HasCompactSupport φ) :
    Integrable (fun t => |φ t| * endNorm 1 (f t)) half := by
  obtain ⟨B,hB⟩ := kφ.isCompact.bddAbove
  let T := max 1 B
  have ht : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hm : Measurable (fun t => endNorm 1 (f t)) :=
    endNorm_meas (L := fun _ => 1) (u := f) measurable_const hf
  have hv : MemLp (fun t => endNorm 1 (f t)) 2 (endMeasure T) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hi T ht)
  have hu : Integrable (fun t => |φ t| * endNorm 1 (f t)) (endMeasure T) :=
    (read_mem hφ.abs T).integrable_mul hv
  have hw := (integrable_indicator_iff (measurableSet_Ioc (a := (0:ℝ)) (b := T)) (μ := volume)
    (f := fun t => |φ t| * endNorm 1 (f t))).mpr hu
  apply (hw.mono_measure (Measure.restrict_le_self (s := Ioi (0:ℝ)) (μ := volume))).congr
  filter_upwards [half_pos] with t hp
  by_cases h : t ≤ T
  · exact indicator_of_mem (show t ∈ Ioc (0:ℝ) T from ⟨hp,h⟩) _
  have he : φ t = 0 := image_eq_zero_of_notMem_tsupport (fun e =>
    h ((hB e).trans (le_max_right _ _)))
  rw [indicator_of_notMem (show t ∉ Ioc (0:ℝ) T from fun e => h e.2)]
  simp [he]

theorem mode_factor (hu : MemLp u 2 (endMeasure 1)) (hv : MemLp v 2 (endMeasure 1))
    (hψ : Continuous ψ) (a b : ℝ) :
    (∫ z in Ioc (0:ℝ) 1, ψ z * (a * u z + b * v z)) =
      a * modePair u ψ + b * modePair v ψ := by
  have h := read_mem hψ 1
  unfold modePair
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (f := fun z => a*(u z*ψ z)) (g := fun z => b*(v z*ψ z))
      ((hu.integrable_mul h).const_mul a) ((hv.integrable_mul h).const_mul b)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by ring

theorem UnitFlow.mode_test_inner (h : UnitFlow R ω₀ l W Q)
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) (sφ : tsupport φ ⊆ Ioi 0)
    (hψ : ContDiff ℝ ∞ ψ) (sψ : tsupport ψ ⊆ Ioo 0 1) :
    (∫ t, deriv φ t * modePair (W t 0) ψ + φ t * modePair (Q t) ψ ∂half) = 0 := by
  have e (t : ℝ) := mode_factor (h.value_mem t) (h.mode_mem t) hψ.continuous (deriv φ t) (φ t)
  simpa only [e] using mode_test h.weak.weak hφ kφ sφ hψ sψ

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.modeDom
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_test_inner

import LengthGrowth.ActualFlow.ModeUnique
import LengthGrowth.ActualFlow.ModeSeries
import LengthGrowth.ActualFlow.ModeSlope

/-! Exact recovery of the curvature and its slope, including both
endpoints. All conclusions hold at every strictly positive time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

def modeCoeffs (W : ℝ → Fin 5 → ℝ → ℝ) (t : ℝ) (i : ℕ) :=
  modeValue W (mode_freq i) t

def modeCosSeries (c : ℕ → ℝ) (z : ℝ) :=
  ∑' i, 2*(mode_freq i * c i)*Real.cos (mode_freq i*z)

theorem UnitFlow.mode_recover (h : UnitFlow R ω l W Q) {t : ℝ} (ht : 0 < t) :
    EqOn (W t 0) (modeSeries (modeCoeffs W t)) (Icc 0 1) ∧
    EqOn (W t 1) (modeCosSeries (modeCoeffs W t)) (Icc 0 1) := by
  have hc : Summable (fun i => |modeCoeffs W t i|) := (h.mode_absolute ht).1
  have hd : Summable (fun i => |mode_freq i*modeCoeffs W t i|) := (h.mode_absolute ht).2
  have he : EqOn (W t 0) (modeSeries (modeCoeffs W t)) (Icc 0 1) := by
    apply mode_unique (h.weak.c₀.uncurry_left t) (mode_series_cont hc)
    intro i
    exact (mode_series_pair hc i).symm
  refine ⟨he,?_⟩
  intro z hz
  have hw : W t 0 =ᶠ[𝓝[Icc (0:ℝ) 1] z] modeSeries (modeCoeffs W t) :=
    eventuallyEq_of_mem self_mem_nhdsWithin (fun _ hx => he hx)
  have h₁ := (mode_series_deriv hd z).hasDerivWithinAt.congr_of_eventuallyEq hw (he hz)
  have ho := uniqueDiffOn_Icc zero_lt_one z hz
  exact ((h.mode_slope ht.le z).hasDerivWithinAt.derivWithin ho).symm.trans
    (h₁.derivWithin ho)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_recover

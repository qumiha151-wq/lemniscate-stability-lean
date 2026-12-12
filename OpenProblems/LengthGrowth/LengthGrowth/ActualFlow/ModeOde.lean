import LengthGrowth.ActualFlow.ModeLimit
import LengthGrowth.ActualFlow.ModePrimitive
import LengthGrowth.ActualFlow.ModeLower

/-! For every mixed sine mode the coefficient of the actual weak
solution is absolutely continuous and satisfies its scalar equation. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

def modeValue (W : ℝ → Fin 5 → ℝ → ℝ) (ξ t : ℝ) :=
  modePair (W t 0) (modeSin ξ)

def modeForce (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (ξ t : ℝ) :=
  modePair (fixedLower (l t) (W t)) (modeSin ξ)

theorem UnitFlow.mode_ode (h : UnitFlow R ω l W Q) {ξ s : ℝ} (hc : Real.cos ξ = 0)
    (hs : 0 < s) (ht : s ≤ T) :
    AbsolutelyContinuousOnInterval (modeValue W ξ) s T ∧
    ∀ᵐ t ∂volume.restrict (Ioc s T), HasDerivAt (modeValue W ξ)
      (modeForce l W ξ t - (l t)⁻¹^4 * ξ^4 * modeValue W ξ t) t := by
  have hi (S : ℝ) (hS : 0 < S) :
      IntegrableOn (fun t => modePair (Q t) (modeSin ξ)) (Ioc 0 S) := by
    have hm := modePair_meas h.weak.time (modeSin_cont ξ)
    have hh : MemLp (fun t => modePair (Q t) (modeSin ξ)) 2 (endMeasure S) :=
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
        (h.mode_square hS (modeSin_cont ξ) (modeSin_bound ξ))
    exact hh.integrable (by norm_num)
  have hv : Continuous (modeValue W ξ) :=
    modePair_cont (f := fun t => W t 0) h.weak.c₀ (modeSin_cont ξ)
  have hd := mode_primitive hv hi
    (fun _ hp hk he => h.mode_limit hp hk he (by unfold modeSin; fun_prop) (modeSin_bound ξ))
    s T hs ht
  have hm : volume.restrict (Ioc s T) ≤ half :=
    Measure.restrict_mono (show Ioc s T ⊆ Ioi 0 from fun _ ht => hs.trans ht.1) le_rfl
  refine ⟨hd.1,?_⟩
  filter_upwards [hd.2,ae_mono hm h.mode_split] with t hy hx
  rw [hx ξ hc] at hy
  exact hy

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_ode

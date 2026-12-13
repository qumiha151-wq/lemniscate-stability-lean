import LengthGrowth.ActualFlow.PureCurve
import LengthGrowth.ActualFlow.LoopTransport
import LengthGrowth.ActualFlow.OdeTraceDiffeo
import LengthGrowth.ActualFlow.LoopChain

/-! Characteristics in normalized time, started at time one. The
auxiliary extension to negative times never affects the forward solution. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω₀ : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}
open scoped ContDiff

variable {Z : ℝ → ℝ → ℝ}

def pureZ (Z : ℝ → ℝ → ℝ) (t : ℝ) := Z (loopClock t - 1)

theorem label_velocity (hz : OdeTrace (labelRate l W) Z) (ht : 1 ≤ t) (u : ℝ) :
    HasDerivAt (fun s => Z (s-1) u) (-loopA l W t (Z (t-1) u) / l t) t := by
  have he := (hz.rate (t-1) u).comp t ((hasDerivAt_id' t).sub_const 1)
  simp only [Function.comp_def,labelRate,labelTime_eq (sub_nonneg.mpr ht),
    mul_one,show 1+(t-1) = t by ring] at he
  exact he

namespace UnitFlow

variable (h : UnitFlow R ω₀ l W Q)
include h

theorem labels_exist : ∃ Z, OdeTrace (labelRate l W) Z ∧ Labels (pureZ Z) := by
  have hv := h.label_space
  have hp : (0:ℝ) < 4 := by norm_num
  obtain ⟨Z,hz⟩ := (odeData_of_periodic (hv 1) hp (label_periodic l W)).solve
  refine ⟨Z,hz,fun t _ => hz.smooth hv (loopClock t - 1),?_,?_⟩
  · intro t _
    obtain ⟨e,he,_,_,hs,_⟩ := hz.diffeo hv hp (label_periodic l W) (loopClock t - 1)
    rw [he] at hs
    exact hs
  · exact fun t _ => hz.shift (odeData_of_periodic (hv 1) hp (label_periodic l W))
      (label_periodic l W) (loopClock t - 1)

theorem carriedX (hz : OdeTrace (labelRate l W) Z) (ht : 1 ≤ t) (u : ℝ) :
    HasDerivAt (fun s => loopX l W s (Z (s-1) u))
      (loopF l W t (Z (t-1) u) * Real.sin (loopTheta l W t (Z (t-1) u))
        - loopX l W t (Z (t-1) u) / 2) t := by
  have hp := zero_lt_one.trans_le ht
  have hl := zero_lt_one.trans_le (h.lower t)
  apply (loop_chain (F := loopX l W) (f := fun s => Z (s-1) u)
    h.loop_cos_local (fun _ hr => h.loopX_z hr) hp
    (h.loopX_time hp _) (label_velocity hz ht u)).congr_deriv
  unfold loopDX
  field_simp
  ring

theorem carriedY (hz : OdeTrace (labelRate l W) Z) (ht : 1 ≤ t) (u : ℝ) :
    HasDerivAt (fun s => loopY l W s (Z (s-1) u))
      (-loopF l W t (Z (t-1) u) * Real.cos (loopTheta l W t (Z (t-1) u))
        - loopY l W t (Z (t-1) u) / 2) t := by
  have hp := zero_lt_one.trans_le ht
  have hl := zero_lt_one.trans_le (h.lower t)
  apply (loop_chain (F := loopY l W) (f := fun s => Z (s-1) u)
    h.loop_sin_local (fun _ hr => h.loopY_z hr) hp
    (h.loopY_time hp _) (label_velocity hz ht u)).congr_deriv
  unfold loopDY
  field_simp
  ring

end UnitFlow

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.labels_exist
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.carriedX
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.carriedY

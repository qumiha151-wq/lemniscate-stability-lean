import SolitonClassification.Sheets.TrackCoordinates

/-! # Uniform speed normalization along a moving arc -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

namespace Series

def factor (z : Frame) := √2/√z.1.2

theorem factor_pos {z : Frame} (i : 0<z.1.2) : 0<factor z := by unfold factor;positivity

def speedAt (s : Series) (d : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  weight (s.g n) (s.phaseShift d t n)

def loadAt (z : Frame) (θ t : ℝ) := atPhase (fast z.1.1.1 z.1.1.2) (t+θ)

theorem loadAt_c (θ : ℝ) : Continuous (fun x : Frame × ℝ => loadAt x.1 θ x.2) := by
  simp only [loadAt,fast,L,at_scale,at_mul,at_add]
  have a := at_c U
  have b := at_c vW
  have c := at_c Selected.u
  fun_prop

variable {s : Series} {a d : ℕ → ℝ} {θ : ℝ} {z : Frame}

theorem speed_limit (v : s.Sampled d θ) (h : Tendsto (s.atFrame a d) atTop (𝓝 z))
    (i : 0<z.1.2) (t : ℝ) :
    Tendsto (fun x => s.speedAt d x.1 x.2) (focus t) (𝓝 (factor z)) := by
  have r := seen_limit v h i t
  have l := (loadAt_c θ).tendsto (z,t) |>.comp (r.prodMk_nhds tendsto_snd)
  have g : Tendsto (fun x => (s.H x.1)⁻¹) (focus t) (𝓝 0) :=
    s.high.inv_tendsto_atTop.comp tendsto_fst
  have w := r.fst_nhds.snd_nhds
  have u := w.add (g.mul l)
  rw [zero_mul,add_zero] at u
  have e := ((w.sqrt.const_mul (√2)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).div u i.ne'))
  have m : √2*√z.1.2*(1/z.1.2)=factor z := by
    unfold factor
    have y := Real.sqrt_pos.mpr i
    field_simp
    rw [Real.sq_sqrt i.le]
  rw [m] at e
  apply e.congr'
  filter_upwards [(show Tendsto Prod.fst (focus t) atTop from tendsto_fst).eventually v] with x k
  rw [speedAt,weight,phaseShift,k.gain,rate_time]
  rfl

end Series

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Series.speed_limit

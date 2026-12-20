import SolitonClassification.Sheets.ProbeExistence

/-! # Scaled velocity for the two launched trajectories -/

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
variable {θ : ℝ} {z : Frame} {J K : Window} {c : ℕ → ℝ} {x y : ℕ → ℝ → Frame}
    (i : 0<z.1.2) (u : ProbeSeries θ z J c x) (v : ProbeSeries (θ+span) z K c y)

include u in
theorem ProbeSeries.projected :
    ∀ᶠ n in atTop, ∀ t∈Icc (0:ℝ) 1, HasDerivWithinAt
      (fun s => longitudinalAt z.2 (x n s))
      ((c n)⁻¹*velocityAt z θ t (c n)⁻¹ (x n t)) (Icc 0 1) t := by
  filter_upwards [u.equation] with n h t b
  have e := h.1.domain t b
  have k : 0<(x n t).1.2 := e.1
  have d := along_rate z.2 k (h.1.derivative t b)
  rw [drive,map_smul,picked e,axis_scale,scalar_speed _ _ _ _ k] at d
  exact d

def gapRate (z : Frame) (θ : ℝ) (c : ℕ → ℝ) (x y : ℕ → ℝ → Frame) (n : ℕ) (t : ℝ) :=
  c n*(velocityAt z θ t (c n)⁻¹ (x n t)-velocityAt z (θ+span) t (c n)⁻¹ (y n t))-
    (speedCorrection θ z t-speedCorrection (θ+span) z t)

include u v i in
theorem probe_speed_limit {s : ℝ} (b : s∈Icc (0:ℝ) 1) :
    Tendsto (fun p => gapRate z θ c x y p.1 p.2) (focus s) (𝓝 0) := by
  have a : Tendsto (fun p => c p.1) (focus s) atTop := u.high.comp tendsto_fst
  have h := speed_difference (t:=Prod.snd) tendsto_snd a (u.small b)
    (u.localLimit s b) i (v.small b) (v.localLimit s b)
  have r (φ : ℝ) : Continuous (speedCorrection φ z) := by
    have q : Continuous (modelWave φ z) :=
      continuous_iff_continuousAt.mpr fun t => (modelWave_d φ i t).continuousAt
    have f := read_cos_c φ
    have g := read_v_c φ
    have l := read_u_c φ
    unfold speedCorrection
    simp_rw [stretch_eq,load,azimuth,depth]
    fun_prop
  have o := h.sub (((r θ).sub (r (θ+span))).tendsto s |>.comp tendsto_snd)
  rw [Pi.sub_apply,sub_self] at o
  exact o
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.probe_speed_limit

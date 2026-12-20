import SolitonClassification.Sheets.ReadingLimits

/-! # Read a converging family on the entire half-wave interval -/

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
variable {ι : Type} {l : Filter ι} {t c : ι → ℝ} {x : ι → Frame}
    {θ s : ℝ} {z : Frame}
    (u : Tendsto t l (𝓝 s)) (h : Tendsto c l atTop)
    (e : Tendsto x l (𝓝 z))
    (j : Tendsto (fun n => c n • (x n-z)) l (𝓝 (modelWave θ z s)))

theorem pulse_read {r : ι → ℝ} (θ : ℝ) (m : Tendsto r l (𝓝 0))
    (u : Tendsto t l (𝓝 s)) (e : Tendsto x l (𝓝 z)) :
    Tendsto (fun n => info z θ (t n) (r n) (x n))
      l (𝓝 (z.1.2,0,0,readCos θ s,readV θ s)) := by
  have a := e.snd_nhds.sub_const z.2
  rw [sub_self] at a
  have q := ((stretch_c θ).tendsto (z,s)).comp (e.prodMk_nhds u)
  have b := m.mul q
  rw [zero_mul] at b
  have k := ((read_cos_c θ).tendsto s).comp u
  have f := ((read_v_c θ).tendsto s).comp u
  exact e.fst_nhds.snd_nhds.prodMk_nhds (a.prodMk_nhds
    (b.prodMk_nhds (k.prodMk_nhds f)))

include u h e j in
theorem pulse_scaled :
    Tendsto (fun n => c n • (info z θ (t n) (c n)⁻¹ (x n)-info z θ (t n) 0 z))
      l (𝓝 (depth θ z s,azimuth θ z s,stretch θ z s,0,0)) := by
  have q := ((stretch_c θ).tendsto (z,s)).comp (e.prodMk_nhds u)
  apply (j.fst_nhds.snd_nhds.prodMk_nhds (j.snd_nhds.prodMk_nhds
    (q.prodMk_nhds (tendsto_const_nhds (x:=((0:ℝ),(0:ℝ))))))).congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n b
  simp [info,Prod.mk_sub_mk,Prod.smul_mk,b.ne']
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.pulse_scaled

import SolitonClassification.Sheets.LaunchedWave

/-! # Many oscillations with any fixed launch phase have the same averaging operator -/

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
open Averaging

def launchSeries (θ : ℝ) : Index → ℝ → Wave →L[ℝ] ℝ :=
  ENat.recTopCoe (fun _ => avg) (fun n => launchRead θ (phase n))

theorem series_cont (θ : ℝ) (n : Index) (v : ℝ → Wave) (h : Continuous v) :
    Continuous (fun t => launchSeries θ n t (v t)) := by
  induction n using ENat.recTopCoe with
  | top => exact avg.continuous.comp h
  | coe n => exact launch_cont θ (phase n) _ h

theorem series_integral (θ : ℝ) (z : Family.Path Wave) :
    Continuous (fun p : Domain => ∫ t in (0:ℝ)..(p.2:ℝ),
      launchSeries θ p.1 t (slice z p.1 t)) := by
  apply continuous_family
  · intro n
    have c := series_cont θ n _ (slice_c z n)
    exact (continuous_iff_continuousAt.mpr fun t => (cumulative_d c t).continuousAt).comp
      continuous_subtype_val
  intro x
  have a : Rapid (atTop ×ˢ 𝓝 x) (fun p : ℕ × Interval => fun t => phase p.1*t+θ) :=
    affine (phase_large.comp tendsto_fst) (fun _ => θ)
  have j (t : ℝ) : Tendsto (fun p : (ℕ × Interval) × ℝ => slice z p.1.1 p.2)
      ((atTop ×ˢ 𝓝 x) ×ˢ 𝓝 t) (𝓝 (slice z ⊤ t)) :=
    (z.continuous.tendsto _).comp
      ((ENat.tendsto_natCast_nhds_top.comp (tendsto_fst.comp tendsto_fst)).prodMk_nhds
        ((clip_c.tendsto _).comp tendsto_snd))
  exact a.average (fun p => series_cont θ _ _ (slice_c z _)) (sample_tracks j)
    (avg.continuous.comp (slice_c z ⊤)) tendsto_const_nhds
    ((continuous_subtype_val.tendsto x).comp tendsto_snd)

def turnSampler (θ : ℝ) : Sampler Wave ℝ where
  pick := launchSeries θ
  bound n _ z := by
    induction n using ENat.recTopCoe with
    | top => exact avg_bound _
    | coe n => exact z.norm_coe_le_norm _
  regular := series_cont θ
  primitive := series_integral θ

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.series_integral

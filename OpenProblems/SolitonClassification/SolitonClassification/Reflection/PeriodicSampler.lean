import SolitonClassification.Reflection.Sampler

/-! # The phase sampler at finite frequency becomes the mean at infinity -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

open Averaging

def periodicRead (r : ℕ → ℝ) : Index → ℝ → Wave →L[ℝ] ℝ :=
  ENat.recTopCoe (fun _ => avg)
    (fun n t => ContinuousMap.evalCLM ℝ ((r n*t:ℝ) : AddCircle cycle))

theorem periodic_cont (r : ℕ → ℝ) (n : Index) (v : ℝ → Wave) (h : Continuous v) :
    Continuous (fun t => periodicRead r n t (v t)) := by
  induction n using ENat.recTopCoe with
  | top => exact avg.continuous.comp h
  | coe n =>
    exact h.eval ((AddCircle.continuous_mk' cycle).comp
      (continuous_const.mul continuous_id'))

theorem periodic_integral {r : ℕ → ℝ} (h : Tendsto r atTop atTop) (z : Path Wave) :
    Continuous (fun p : Domain => ∫ t in (0:ℝ)..(p.2:ℝ),
      periodicRead r p.1 t (slice z p.1 t)) := by
  apply continuous_family
  · intro n
    have c := periodic_cont r n _ (slice_c z n)
    exact (continuous_iff_continuousAt.mpr fun t => (cumulative_d c t).continuousAt).comp
      continuous_subtype_val
  intro x
  have a : Rapid (atTop ×ˢ 𝓝 x) (fun p : ℕ × Interval => fun t => r p.1*t) := by
    simpa only [add_zero] using! affine (h.comp tendsto_fst) (fun _ => 0)
  have j (t : ℝ) : Tendsto (fun p : (ℕ × Interval) × ℝ => slice z p.1.1 p.2)
      ((atTop ×ˢ 𝓝 x) ×ˢ 𝓝 t) (𝓝 (slice z ⊤ t)) :=
    (z.continuous.tendsto _).comp
      ((ENat.tendsto_natCast_nhds_top.comp (tendsto_fst.comp tendsto_fst)).prodMk_nhds
        ((clip_c.tendsto _).comp tendsto_snd))
  exact a.average (fun p => periodic_cont r p.1 _ (slice_c z p.1)) (sample_tracks j)
    (avg.continuous.comp (slice_c z ⊤)) tendsto_const_nhds
    ((continuous_subtype_val.tendsto x).comp tendsto_snd)

def periodic {r : ℕ → ℝ} (h : Tendsto r atTop atTop) : Sampler Wave ℝ where
  pick := periodicRead r
  bound n t z := by
    induction n using ENat.recTopCoe with
    | top => exact avg_bound _
    | coe n => exact z.norm_coe_le_norm _
  regular := periodic_cont r
  primitive := periodic_integral h

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.periodic_integral
#print axioms ClosedSimilarity.Limits.Selected.Family.periodic

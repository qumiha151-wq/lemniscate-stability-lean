import SolitonClassification.Counting.ContinuousPhase

/-! # Convergence at any offset measured from an integer wave -/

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

namespace Counting
open Series

def elapsedWaves (s : Series) (m : ℕ → ℕ) (n : ℕ) := Cycles.duration (s.p n) (m n)

variable {s : Series} {a d x : ℕ → ℝ} {m : ℕ → ℕ} {σ t θ T R : ℝ}

theorem past_wave (b : s.LaunchAt σ t θ a d)
    (h : Tendsto (elapsedWaves s m) atTop (𝓝 T)) (p : Tendsto (clockAt s x) atTop (𝓝 R))
    (i : 0<T+R) :
    Tendsto (s.atFrame a (shift s (s.nextWave d m) x)) atTop (𝓝 (modelEnd σ t (T+R) 0)) := by
  have v : shift s (s.nextWave d m) x=shift s d (fun n => waves (m n)+x n) := by
    funext n
    rw [shift,shift,arcTime,arcTime,nextWave,time_add,time_waves]
    ring
  rw [v]
  apply at_phase b i
  exact (h.add p).congr fun n => by rw [clockAt,elapsedWaves,clockAt,time_add,time_waves]

theorem point_reading (b : s.LaunchAt σ t θ a d)
    (h : Tendsto (elapsedWaves s m) atTop (𝓝 T)) (p : Tendsto (clockAt s x) atTop (𝓝 R))
    (i : 0<T+R) :
    Tendsto (fun n => draw (s.seen a (s.nextWave d m) n (x n))) atTop
      (𝓝 (ovalPosition σ t (T+R))) :=
  (draw_smooth (end_data b.ratio σ (T+R) 0).1).continuousAt.tendsto.comp (past_wave b h p i)

structure Station (s : Series) (a d : ℕ → ℝ) (θ : ℝ) (z : Frame) : Prop where
  sample : s.Sampled d θ
  zero : Zero θ
  live : 0<z.1.2
  near : ∀ x, Tendsto (clockAt s x) atTop (𝓝 0) →
    Tendsto (s.atFrame a (shift s d x)) atTop (𝓝 z)

theorem station (b : s.LaunchAt σ t θ a d)
    (h : Tendsto (elapsedWaves s m) atTop (𝓝 T)) (i : 0<T) :
    Station s a (s.nextWave d m) θ (modelEnd σ t T 0) := by
  refine ⟨s.next_launch b.start m,b.zero,(end_data b.ratio _ _ _).1,?_⟩
  intro x p
  simpa only [add_zero] using past_wave b h p (by linarith)

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.past_wave
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.point_reading
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.station

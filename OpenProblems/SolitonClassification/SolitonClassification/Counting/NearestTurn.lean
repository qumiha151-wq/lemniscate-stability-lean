import SolitonClassification.Counting.OffsetBound

/-! # A collision in a nearest-turn strip has vanishing residual slow time -/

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

variable {s : Series} {a d x y : ℕ → ℝ} {m l : ℕ → ℕ} {σ t θ T R : ℝ} {k : ℕ}

theorem add_clock (s : Series) (m l : ℕ → ℕ) {T W : ℝ}
    (p : Tendsto (elapsedWaves s m) atTop (𝓝 T))
    (q : Tendsto (elapsedWaves s l) atTop (𝓝 W)) :
    Tendsto (elapsedWaves s (fun n => m n+l n)) atTop (𝓝 (T+W)) :=
  (p.add q).congr fun _ => (duration_add _ _ _).symm

theorem nearest_turn (b : s.LaunchAt σ t θ a d) (p : s.Many m T)
    (i : lapTime t≤T)
    (q : Tendsto (elapsedWaves s l) atTop (𝓝 (k*lapTime t)))
    (h : ∀ᶠ n in atTop, x n∈Icc (-crest) crest)
    (u : ∀ᶠ n in atTop, s.meet (s.phaseShift (s.nextWave d m) span)
      (s.nextWave (s.nextWave d m) l) n (x n) (y n))
    (w : Tendsto (clockAt s (fun n => -y n)) atTop (𝓝 R))
    (v : |R|≤lapTime t/2) : R=0 := by
  have z := turn_positive t
  have A : 0≤k*lapTime t := by positivity
  have B : 0<T+k*lapTime t+R := by linarith [(abs_le.mp v).1]
  have c := clock_bounded (x:=fun n => x n+span) (a:=-crest+span) (b:=crest+span)
    (h.mono fun _ e => ⟨add_le_add_left e.1 _,add_le_add_left e.2 _⟩) s
  have P := point_reading b p.2 c (by linarith)
  rw [add_zero] at P
  have Q := point_reading b (add_clock s m l p.2 q) w B
  have V : ovalPosition σ t T=ovalPosition σ t (T+k*lapTime t+R) := by
    apply tendsto_nhds_unique_of_eventuallyEq P Q
    rw [←s.advance_add]
    filter_upwards [u] with n f
    rw [←s.seen_shift _ _ _ _ span,seen,seen,atFrame,atFrame,draw_eq]
    exact f
  have g := identify_turn b.sign b.ratio V k (by linarith [(abs_le.mp v).1])
    (by linarith [(abs_le.mp v).2])
  linarith

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.nearest_turn

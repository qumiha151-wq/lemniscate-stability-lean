import SolitonClassification.Limits.RotationLaw

/-! # Reading the two integer indices directly from a support period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def turns (p : Profile) (u : ℝ) := (round (|p.totalTurn u|/π)).toNat

def waves (p : Profile) (u : ℝ) :=
  (p.zerosOn 0 u (crossings p.c.k)).ncard/2

def massRatio (t : ℝ) := 2*quarterMass t/period

def measuredAngle (p : Profile) (u : ℝ) :=
  ((waves p u:ℝ)/turns p u)^2*(|p.totalTurn u|/(turns p u*π)-1)

theorem read_turns {p : ℕ → Profile} {u : ℕ → ℝ} {k : ℕ}
    (l : Tendsto (fun n => |(p n).totalTurn (u n)|) atTop (𝓝 (k*π))) :
    ∀ᶠ n in atTop, turns (p n) (u n)=k := by
  have d := l.div_const π
  rw [mul_div_cancel_right₀ _ pi_pos.ne'] at d
  have i : Ico ((k:ℝ)-1/2) (k+1/2) ∈ 𝓝 (k:ℝ) :=
    Ico_mem_nhds (by linarith) (by linarith)
  filter_upwards [d.eventually i] with n h
  have y : round (|(p n).totalTurn (u n)|/π)=(k:ℤ) := by
    rw [round_eq_iff,Int.cast_natCast]
    exact h
  rw [turns,y,Int.toNat_natCast]

theorem read_waves {p : Profile} {u : ℝ} {g : p.slow.Chart} {k : ℕ} (v : p.Runs g u k) :
    waves p u=k ∧ p.inflections 0 u=2*(waves p u:ℝ)/p.H := by
  have c := (v.counted Subset.rfl (fun _ h => h.1) 0).2
  rw [zero_add] at c
  have i : waves p u=k := by rw [waves,c];omega
  refine ⟨i,?_⟩
  rw [i,Profile.inflections,Profile.normalizedCount,c]
  push_cast;rfl

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.read_turns
#print axioms ClosedSimilarity.Limits.Selected.read_waves

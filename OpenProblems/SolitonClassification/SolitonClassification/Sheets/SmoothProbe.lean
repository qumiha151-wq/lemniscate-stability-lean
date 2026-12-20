import SolitonClassification.Sheets.WindowSeries

/-! # A continuous family of divided trajectories through zero time -/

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
def probeInput (z : Frame) (ε : ℝ) : Start Coeff Frame := ((ε,ε,0),z)

def TestPath (θ : ℝ) (z : Frame) (ε : ℝ) (f : ℝ → Frame) :=
  ScaledPath (probe θ span) (windowForce span) (admissibleAt span) (probeInput z ε) f

theorem probe_smooth (θ : ℝ) {z : Frame} (i : 0<z.1.2) :
    ∃ S : ℝ → Family.Path Frame, ContinuousAt S 0 ∧
      EqOn (slice (S 0) ⊤) (modelWave θ z) (Icc 0 1) ∧
      ∀ᶠ ε in 𝓝 0, TestPath θ z ε (slice (S ε) ⊤) := by
  let a (ε : ℝ) : Family.Data (Start Coeff Frame) := Family.constant (probeInput z ε)
  let y (_ : ℝ) : Family.Data Frame := Family.constant 0
  have e : ((0,0),z)∈admissibleAt span := in_arena _ i
  have b : (probe θ span).Solves (windowForce span ∘ inflate)
      (inflate ⁻¹' admissibleAt span) ⊤ (a 0 ⊤) (y 0 ⊤) (modelWave θ z) :=
    frozen_solves _ _ e
  have d : ContDiff ℝ ∞ a := by unfold a probeInput;fun_prop
  obtain ⟨_,S,k,h⟩ := b.averaging (a:=0) (q:=a) (x:=y)
    ((admissible_open _).preimage inflate_smooth.continuous)
    ((window_cd span).comp inflate_smooth.contDiffOn (fun _ m => m))
    (Eventually.of_forall fun _ => d.contDiffAt)
    (Eventually.of_forall fun _ => contDiffAt_const)
  exact ⟨S,h.self_of_nhds.1.continuousAt,k,h.mono fun _ r => r.2 ⊤ le_top⟩

theorem TestPath.end_value {θ ε : ℝ} {z : Frame} {f : ℝ → Frame} {J : Window}
    (h : TestPath θ z ε f)
    (k : Gives (probe θ span) (windowForce span) (admissibleAt span) J (probeInput z ε)) :
    f 1=J (probeInput z ε) := by
  obtain ⟨_,t,b⟩ := k
  unfold TestPath ScaledPath at h
  exact (h.unique t ((admissible_open _).preimage inflate_smooth.continuous)
    ((window_cd span).comp inflate_smooth.contDiffOn (fun _ m => m))
    (right_mem_Icc.mpr zero_le_one)).trans b
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.probe_smooth

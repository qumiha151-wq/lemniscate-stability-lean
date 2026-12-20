import SolitonClassification.Counting.OrbitSequence

/-! # The zero strip includes the diagonal and needs no long return -/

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

variable {N k r : ℕ}
namespace Visit

def launch (v : Visit N k r) := v.s.nextWave v.d v.m
def first (v : Visit N k r) := v.s.phaseShift v.launch span
def second (v : Visit N k r) := v.s.nextWave v.launch (jump N v.M k)
def refAngle (v : Visit N k r) := v.a+(fun _ : ℕ => turnAngle v.σ k)
def center (v : Visit N k r) := modelEnd v.σ v.t v.T 0

theorem second_zero (v : Visit N 0 r) : v.second=v.launch := by
  funext n
  simp [second,nextWave,jump,Cycles.duration]

theorem ref_zero (v : Visit N 0 r) : v.refAngle=v.a := by
  funext n
  simp [refAngle,turnAngle]

theorem here (v : Visit N k r) :
    Tendsto (v.s.atFrame v.a v.launch) atTop (𝓝 v.center) :=
  at_waves v.start v.many

theorem at_origin (v : Visit N 0 r) :
    v.s.Pairing v.θ v.a v.first v.refAngle v.second v.center (r/(N:ℝ)) := by
  have e := v.residue_eq 0
  rw [zero_residue] at e
  subst r
  rw [second_zero,ref_zero,Nat.cast_zero,zero_div]
  have m := v.s.next_launch v.start.start v.m
  apply pairing_of_fraction v.start.zero m m (end_data v.start.ratio _ _ _).1 v.here v.here
  simp only [sub_self,smul_zero,zero_smul]
  exact tendsto_const_nhds

theorem pair (v : Visit N k r) :
    v.s.Pairing v.θ v.a v.first v.refAngle v.second v.center (r/(N:ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl|i
  · exact v.at_origin
  exact (v.turns.round_return v.index i v.residue_eq).fractional v.start v.many

theorem aligned (v : Visit N k r) : ∀ᶠ n in atTop,
    rigid (v.s.p n) (v.a n)=rigid (v.s.p n) (v.refAngle n) :=
  Eventually.of_forall fun _ => same_rigid (spin_turn v.start.sign k)

end Visit

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.at_origin
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.pair

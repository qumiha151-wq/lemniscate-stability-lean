import SolitonClassification.Limits.OutputBounds

/-! # A short traversal measured in units of the actual maximum stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

structure TwoLap (p : Profile) (v : ℝ) : Prop where
  lap : p.SupportLap v
  count : (p.zerosOn 0 v (crossings p.c.k)).ncard=2

theorem TwoLap.returns {p : Profile} {v : ℝ} (j : TwoLap p v) : Returns p (p.totalTurn v) :=
  ⟨v,j.lap,j.count,rfl⟩

theorem TwoLap.runs {p : Profile} {v : ℝ} (j : TwoLap p v) (g : p.slow.Chart) :
    p.Runs g v 1 := by
  obtain ⟨k,a⟩ := p.runs j.lap g
  have m := (a.counted Subset.rfl (fun _ i => i.1) 0).2
  rw [zero_add,j.count] at m
  have i : k=1 := by omega
  subst k
  exact a

def fastLength := √2*cycle
def fastTurn := fastLength*omega0

theorem turn_value {q : ℝ} (b : q^2=3*γ) : |√2*cycle*(-q/3)|=fastTurn := by
  have k := cycle_pos
  have d : |(-q/3)|=omega0 := by
    apply (sq_eq_sq₀ (abs_nonneg _) omega0_pos.le).mp
    rw [sq_abs,div_pow,neg_sq,b]
    linarith [freq]
  rw [abs_mul,d,abs_of_pos (by positivity : (0:ℝ)<√2*cycle)]
  rfl

structure Rates (p : Profile) (v C : ℝ) : Prop where
  length : |p.H*v-fastLength|≤C/p.H
  turn : |p.H*(|p.totalTurn v|)-fastTurn|≤C/p.H
  minimum : |p.minimumStress-1|≤C/p.H

theorem Rates.mono {p : Profile} {v C D : ℝ} (a : Rates p v C) (i : C≤D) : Rates p v D :=
  let k := div_le_div_of_nonneg_right i p.Hp.le
  ⟨a.length.trans k,a.turn.trans k,a.minimum.trans k⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.TwoLap.runs
#print axioms ClosedSimilarity.Limits.Branch.turn_value

import SolitonClassification.Mirror.CompactMarks

/-! # Counting half-turns and waves along a high-stress family -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

structure LongSeries (δ : ℝ) (N : ℕ) (p : ℕ → Profile) (M : ℕ → ℕ) : Prop where
  pos : 0<δ
  large : Tendsto (fun n => (p n).H) atTop atTop
  stress : ∀ n, δ≤(p n).minimumStress
  counted : ∀ n, Counted N (M n) (p n)
  long : ∀ n, ¬(p n).TwoRoots

namespace LongSeries
variable {δ : ℝ} {N : ℕ} {p : ℕ → Profile} {M : ℕ → ℕ} (v : LongSeries δ N p M)
include v

theorem returns (n : ℕ) : Returns δ (N*(2*π)) (p n) (p n).length :=
  ⟨v.stress n,(p n).lap,.inr (by rw [full_turn,(v.counted n).winding])⟩

theorem index : ∀ᶠ n in atTop, waves (p n) (p n).length=M n := by
  obtain ⟨R,r⟩ := high_chart v.pos
  filter_upwards [v.large.eventually (eventually_ge_atTop R)] with n b
  obtain ⟨g⟩ := r _ b (v.stress n)
  exact (read_waves ((v.counted n).runs g)).1

theorem many : Tendsto M atTop atTop :=
  (waves_infinite v.pos v.large
    (Eventually.of_forall fun n => ⟨v.long n,v.returns n⟩)).congr' v.index

theorem number : ∀ᶠ n in atTop, turns (p n) (p n).length=2*N := by
  apply read_turns
  simp_rw [full_turn,fun n => (v.counted n).winding]
  push_cast
  rw [show 2*(N:ℝ)*π=N*(2*π) by ring]
  exact tendsto_const_nhds

theorem axes : Tendsto (fun n => stressRatio (p n)) atTop (𝓝 target) :=
  observed_axes v.large (fun n => (p n).lap) (fun _ => closed_return _)
    (fun n => (v.returns n).size) (Eventually.of_forall v.long) v.pos
    (Eventually.of_forall v.stress)

end LongSeries

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.many
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.number
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.LongSeries.axes

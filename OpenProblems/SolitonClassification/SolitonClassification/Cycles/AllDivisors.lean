import SolitonClassification.Cycles.DivisorReturn

/-! # Simultaneous thresholds for all divisors of twice the turning number -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

def Splits (δ : ℝ) (N d : ℕ) (p : Profile) :=
  δ≤p.minimumStress → ¬p.TwoRoots → ∀ m : ℕ, Mirror.Counted N (d*m) p →
    ∀ g : p.slow.Chart, ∃ u, p.Runs g u m

theorem splits {δ : ℝ} (l : 0<δ) {N d : ℕ} (i : 0<d) (t : d ∣ 2*N) :
    ∃ R, ∀ p : Profile, R≤p.H → Splits δ N d p := by
  obtain ⟨k,c⟩ := t
  apply by_large_sequence
  intro p h f
  unfold Splits at f
  push Not at f
  choose m q g w using fun n => (f n).2.2
  have v : LongSeries δ N p (fun n => d*m n) :=
    ⟨l,h,fun n => (f n).1,q,fun n => (f n).2.1⟩
  obtain ⟨φ,Y,W,L,r,a,y,e,_⟩ := turn_subsequence l h (fun n => (v.returns n).lower)
    (fun n => (q n).winding.le)
  obtain ⟨n,z,b⟩ := (divisor_limit (m:=m ∘ φ) (v.extract r) a e y (fun n => g (φ n)) i
    c.symm).exists
  exact w _ z b

theorem all_divisors {δ : ℝ} (l : 0<δ) {N : ℕ} (j : 0<N) :
    ∃ R, ∀ p : Profile, R≤p.H → ∀ d, d ∣ 2*N → Splits δ N d p := by
  have v : ∀ᶠ R : ℝ in atTop, ∀ d∈(2*N).divisors, ∀ p : Profile, R≤p.H → Splits δ N d p := by
    apply (Finset.eventually_all _).mpr
    intro d w
    have y := (Nat.mem_divisors.mp w).1
    obtain ⟨S,h⟩ := splits l (Nat.pos_of_dvd_of_pos y (by omega)) y
    filter_upwards [eventually_ge_atTop S] with R a p k
    exact h p (a.trans k)
  obtain ⟨R,b⟩ := v.exists
  exact ⟨R,fun p a d t => b d (Nat.mem_divisors.mpr ⟨t,by omega⟩) p a⟩

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.splits
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.all_divisors

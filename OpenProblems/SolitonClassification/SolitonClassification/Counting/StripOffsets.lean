import SolitonClassification.Counting.ZeroReturn

/-! # Apply the real-offset bound in every strip, including the diagonal strip -/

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

def cell := Ico (-crest) crest

variable {N k r : ℕ}
namespace Visit
variable (v : Visit N k r)

def Hit (n : ℕ) (x y : ℝ) :=
  x∈cell ∧ y∈strip N (v.M n) k ∧ v.s.meet v.first v.second n x y

variable {x y : ℕ → ℝ} {X R : ℝ}

theorem bounded (h : ∀ᶠ n in atTop, v.Hit n (x n) (y n)) (u : Tendsto x atTop (𝓝 X))
    (w : Tendsto (clockAt v.s (fun n => -y n)) atTop (𝓝 R)) (i : |R|≤lapTime v.t/2) :
    ∃ C, ∀ᶠ n in atTop, y n∈Icc (-C) C :=
  bounded_offsets v.start v.many v.after (v.turns.round_limit v.index)
    (tendsto_const_nhds (x:=turnAngle v.σ k)) (Eventually.of_forall fun _ => spin_turn v.turns.sign k)
    v.pair (h.mono fun _ j => Ico_subset_Icc_self j.1) u (h.mono fun _ j => j.2.2) w i

theorem compact (h : ∀ᶠ n in atTop, v.Hit n (x n) (y n)) :
    ∃ X∈Icc (-crest) crest, ∃ Y : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 X) ∧ Tendsto (y ∘ φ) atTop (𝓝 Y) := by
  obtain ⟨X,j,φ,m,u⟩ := (isCompact_Icc (a:=-crest) (b:=crest)).tendsto_subseq'
    (x:=x) (h.mono fun _ i => Ico_subset_Icc_self i.1).frequently
  obtain ⟨R,i,ψ,l,w⟩ := (v.sub m).turns.strip_compact (y:=y ∘ φ) v.index
    ((m.tendsto_atTop.eventually h).mono fun _ q => q.2.1)
  have g := m.comp l
  obtain ⟨C,b⟩ := (v.sub g).bounded (x:=x ∘ (φ ∘ ψ)) (y:=y ∘ (φ ∘ ψ))
    (g.tendsto_atTop.eventually h) (u.comp l.tendsto_atTop) w i
  obtain ⟨Y,_,τ,p,z⟩ := isCompact_Icc.tendsto_subseq' b.frequently
  exact ⟨X,j,Y,φ ∘ ψ ∘ τ,m.comp (l.comp p),
    u.comp (l.comp p).tendsto_atTop,z⟩

end Visit

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Visit.compact

import SolitonClassification.Counting.RoundedClosure

/-! # Subsequences of a closed family preserve the marking and the slow clock -/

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

def restrict (s : Series) {φ : ℕ → ℕ} (h : StrictMono φ) : Series where
  p := s.p ∘ φ
  g := fun n => s.g (φ n)
  high := s.high.comp h.tendsto_atTop
  limit := s.limit.comp h.tendsto_atTop
  safe := h.tendsto_atTop.eventually s.safe

variable {N k r : ℕ} {s : Series} {σ t θ : ℝ} {a d : ℕ → ℝ} {M : ℕ → ℕ} {φ : ℕ → ℕ}

theorem sub_launch (v : s.LaunchAt σ t θ a d) (h : StrictMono φ) :
    (restrict s h).LaunchAt σ t θ (a ∘ φ) (d ∘ φ) :=
  ⟨v.sign,v.ratio,v.zero,h.tendsto_atTop.eventually v.start,v.crest.comp h.tendsto_atTop⟩

theorem Turns.sub (c : Turns s σ t N M) (h : StrictMono φ) :
    Turns (restrict s h) σ t N (M ∘ φ) where
  positive := c.positive
  ratio := c.ratio
  sign := c.sign
  count := ⟨c.count.1.comp h.tendsto_atTop,c.count.2.comp h.tendsto_atTop⟩
  prime := fun n => c.prime (φ n)
  runs := fun n => c.runs (φ n)
  winding := h.tendsto_atTop.eventually c.winding

structure Survey (N : ℕ) where
  s : Series
  σ : ℝ
  t : ℝ
  θ : ℝ
  M : ℕ → ℕ
  a : ℕ → ℝ
  d : ℕ → ℝ
  turns : Turns s σ t N M
  start : s.LaunchAt σ t θ a d

def Survey.sub (c : Survey N) (h : StrictMono φ) : Survey N :=
  ⟨restrict c.s h,c.σ,c.t,c.θ,c.M ∘ φ,c.a ∘ φ,c.d ∘ φ,c.turns.sub h,sub_launch c.start h⟩

structure Visit (N k r : ℕ) extends Survey N where
  index : k<N
  residue_eq : ∀ n, residue N (M n) k=r
  m : ℕ → ℕ
  T : ℝ
  many : s.Many m T
  after : lapTime t≤T

def Visit.sub (v : Visit N k r) (h : StrictMono φ) : Visit N k r :=
  ⟨v.toSurvey.sub h,v.index,fun n => v.residue_eq (φ n),v.m ∘ φ,v.T,
    ⟨v.many.1.comp h.tendsto_atTop,v.many.2.comp h.tendsto_atTop⟩,v.after⟩

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Turns.sub
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.sub_launch

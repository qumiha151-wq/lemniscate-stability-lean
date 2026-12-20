import SolitonClassification.Mirror.MirrorIdentity

/-! # Primitive pure expanders with an exact signed turn and simple inflections -/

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

def First (q : Profile) :=
  ∀ a : ℝ, 0<a → Function.Periodic q.X a → q.c.period≤a

structure Marked (σ : ℝ) (N M : ℕ) (q : Profile) : Prop where
  sign : Sign σ
  winding : 0<N
  prime : Nat.Coprime N M
  pure : q.a=1 ∧ q.b=0
  origin : 0<q.c.k 0
  reflection : Vertical q.X
  first : First q
  rotation : q.rotation=σ*N*(2*π)
  simple : ∀ s, q.c.k s=0 → q.c.v s≠0
  zeros : ∀ s, (Ico s (s+q.c.period) ∩ {x | q.c.k x=0}).Finite ∧
    (Ico s (s+q.c.period) ∩ {x | q.c.k x=0}).ncard=2*M
  inflections : ∀ s, (Ico s (s+q.c.period) ∩ crossings q.c.k).ncard=2*M

namespace Wind
variable {σ : ℝ} {N M d : ℕ} {p : Journey} (h : Wind σ N M d p)

def actual := p.profile h.copies h.closes

include h

theorem position : h.actual.X=p.curve := p.profile_X _ _

theorem shortest : First h.actual := by
  intro a v e
  rw [h.position] at e
  obtain ⟨l,w,rfl⟩ := h.primitive v e
  exact le_mul_of_one_le_left h.actual.c.period_pos.le (by exact_mod_cast w : (1:ℝ)≤l)

theorem marked : Marked σ N M h.actual := by
  refine ⟨h.sign,h.winding,h.prime,⟨rfl,rfl⟩,p.k_pos,?_,h.shortest,(p.total _).trans h.turn,
    p.simple,?_,?_⟩
  · rw [h.position];exact vertical _
  · intro s
    have v := p.counts (Z:={x | p.k x=0}) (fun _ a => a.1) Subset.rfl d s
    rw [mul_assoc,←h.cycles] at v
    exact v
  intro s
  have v := p.regular_crossings d s
  rw [mul_assoc,←h.cycles] at v
  exact v

end Wind

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Wind.marked

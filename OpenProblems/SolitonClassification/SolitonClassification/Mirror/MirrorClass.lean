import SolitonClassification.Mirror.ShortImage

/-! # All three examples meet identical physical thresholds and counting conditions -/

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

structure Eligible (B δ : ℝ) (N M : ℕ) (p : Profile) : Prop extends Counted N M p where
  first : First p
  high : B≤p.H
  stress : δ≤p.minimumStress
  mirror : HasMirror p

structure Member (B δ : ℝ) (N M d : ℕ) (p : Profile) : Prop extends Eligible B δ N M p where
  pure : p.a=1 ∧ p.b=0
  simple : ∀ s, p.c.k s=0 → p.c.v s≠0
  order : (rotations p).ncard=d

theorem Packet.member {p : Journey} {σ a B δ ε : ℝ} {N M : ℕ}
    (h : Packet σ a B δ ε N M p) :
    Member B δ N M (copies M) h.wind.actual :=
  ⟨⟨h.wind.marked.counted,h.wind.shortest,h.high.le,h.lower.le,h.symmetries.1⟩,
    h.wind.marked.pure,h.wind.marked.simple,h.symmetries.2⟩

theorem short_member {N : ℕ} (i : 0<N) (B : ℝ) {δ ε : ℝ} (u : δ<1) (e : 0<ε) :
    ∀ᶠ M in atTop, Nat.Coprime N M → ∃ p : Profile,
      Member B δ N M M p ∧ p.TwoRoots ∧ |p.minimumStress-1|<ε := by
  obtain ⟨S,y⟩ := short_mirror
  obtain ⟨T,z⟩ := short_axes (lt_min e (sub_pos.mpr u))
  filter_upwards [short_exists (max B (max S T)) i] with M h v
  obtain ⟨p,b,r⟩ := h v
  simp only [max_lt_iff] at b
  have d := y p b.2.1.le r.two (cycle_nonzero r i)
  have k := lt_min_iff.mp (z p b.2.2.le r.two)
  have t : δ≤p.minimumStress := by linarith [(abs_lt.mp k.2).1]
  refine ⟨p,⟨⟨cycle_counted r,r.first,b.1.le,t,d⟩,r.pure,r.simple,?_⟩,r.two,k.1⟩
  exact cycle_order r (by exact_mod_cast i.ne')

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Packet.member
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.short_member

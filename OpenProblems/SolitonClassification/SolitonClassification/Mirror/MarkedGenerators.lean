import SolitonClassification.Mirror.MirrorPointSet

/-! # A primitive nonshort profile and exactly two geometric marks per least support lap -/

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

structure Packet (σ a B δ ε : ℝ) (N M : ℕ) (p : Journey) : Prop where
  index : p.j=oscillations M
  many : 1<p.j
  angle : p.turn=angleGoal σ (quarters N M)
  primitive : p.Primitive
  wind : Wind σ N M (copies M) p
  high : B<wind.actual.H
  lower : δ<wind.actual.minimumStress
  marks : Locations a ε (quarters N M) (oscillations M) p.length wind.actual

theorem Grid.packets {σ a : ℝ} {N : ℕ} {U V : ℕ → Journey} (g : Grid σ a N U V)
    (B : ℝ) {δ ε : ℝ} (d : δ<target^2) (i : 0<ε) :
    ∀ᶠ M in atTop, Nat.Coprime N M → Packet σ a B δ ε N M (combine U V M) := by
  filter_upwards [g.above B d i,g.laps B,g.primitive,
    oscillations_large.eventually (eventually_gt_atTop 1)] with M h e w m c
  obtain ⟨u,_,y,b,l⟩ := h c
  obtain ⟨j,t,_,_,_,k⟩ := e c
  exact ⟨j,j.symm ▸ m,t.rotation.symm.trans k,w c,u,y,b,l⟩

theorem Packet.support {σ a B δ ε : ℝ} {N M : ℕ} {p : Journey} (f : Packet σ a B δ ε N M p) :
    Marked σ N M f.wind.actual ∧ ¬f.wind.actual.TwoRoots ∧
    f.wind.actual.SupportLap f.wind.unitLap ∧
    (∀ u, f.wind.actual.SupportLap u → f.wind.unitLap≤u) ∧
    f.wind.actual.c.period=copies M*(f.wind.actual.A*f.wind.unitLap) ∧
    Ico 0 p.length ∩ {s | MirrorPoint f.wind.actual.X s}=({0,p.length/2}:Set ℝ) :=
  ⟨f.wind.marked,f.wind.nonshort f.primitive f.many,f.wind.support,f.wind.least f.primitive,
    f.wind.copies_eq,f.wind.exact_marks f.primitive⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Grid.packets
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Packet.support

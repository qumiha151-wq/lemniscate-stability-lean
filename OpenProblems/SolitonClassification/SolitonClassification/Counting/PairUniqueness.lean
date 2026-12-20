import SolitonClassification.Counting.PairCoverage

/-! # A first parameter recovers its turn, hence also the second parameter -/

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

variable {p : Profile} {g : p.slow.Chart} {N M : ℕ} {d : ℝ}
    {i j : Address N M} {s t s' t' : ℝ} (h : Grid g d N M)
include h

theorem Grid.record {x y : ℝ} (i : Address N M)
    (w : RowHit g (rowStart p d i.1) N M (turn i) x y) :
    fitsLabel N (residue N M (turn i)) x ∧ RowAngle g (rowStart p d i.1) N M (turn i) x y ∧
    ∀ u v, RowHit g (rowStart p d i.1) N M (turn i) u v → u=x ∧ v=y := by
  obtain ⟨a,b,_,f,r,z⟩ := h.single i
  obtain ⟨rfl,rfl⟩ := z x y w
  exact ⟨f,r,z⟩

theorem Grid.collision (a : Encodes g d i s t) : Collision p s t ∧ Transverse p s t := by
  obtain ⟨x,y,w,rfl,rfl⟩ := a
  exact hit_value g w (h.record i w).2.1

theorem Grid.unique (a : Encodes g d i s t) (b : Encodes g d i s' t') : s=s' ∧ t=t' := by
  obtain ⟨x,y,w,rfl,rfl⟩ := a
  obtain ⟨u,v,m,rfl,rfl⟩ := b
  obtain ⟨rfl,rfl⟩ := (h.record i w).2.2 u v m
  exact ⟨rfl,rfl⟩

theorem Grid.address (v : p.Runs g p.length M) (b : Nat.Coprime N M)
    (a : Encodes g d i s t) (a' : Encodes g d j s t') : i=j := by
  obtain ⟨x,y,w,e,_⟩ := a
  obtain ⟨u,z,m,f,_⟩ := a'
  obtain ⟨c,rfl⟩ := first_unique g v d w.1 m.1 (e.trans f.symm)
  have q := unique_fit (h.record i w).1 (h.record j m).1
  have t₁ := residue_inj b (turn_index i).2 (turn_index j).2 q
  exact Prod.ext c (Fin.ext (Nat.succ.inj t₁))

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Grid.collision
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Grid.unique
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.Grid.address

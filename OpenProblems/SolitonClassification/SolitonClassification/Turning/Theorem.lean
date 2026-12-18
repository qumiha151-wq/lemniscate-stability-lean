import SolitonClassification.Turning.Balance

/-! # Rigidity at zero total turn -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem Physical.Crossings.only {C : ClosedUnitFrenetCurve} {l r : ℝ}
    (p : Physical.Crossings C l r) {s : ℝ} (i : s ∈ Ico l (l+C.period)) :
    C.positionCurvature s=0 ↔ s=l ∨ s=r := by
  constructor
  · intro h
    rcases i.1.eq_or_lt with e|e
    · exact Or.inl e.symm
    rcases lt_trichotomy s r with u|u|u
    · exact False.elim (h.not_gt (p.pos s ⟨e,u⟩))
    · exact Or.inr u
    · exact False.elim (h.not_lt (p.neg s ⟨u,i.2⟩))
  · rintro (rfl|rfl)
    · exact p.kl
    · exact p.kr

theorem Physical.Crossings.periodic_only {C : ClosedUnitFrenetCurve} {l r : ℝ}
    (p : Physical.Crossings C l r) (s : ℝ) :
    C.positionCurvature s=0 ↔
      ∃ m : ℤ,s=l+m • C.period ∨ s=r+m • C.period := by
  constructor
  · intro h
    obtain ⟨m,i,_⟩ := existsUnique_sub_zsmul_mem_Ico C.period_pos s l
    have u : C.positionCurvature (s-m • C.period) = C.positionCurvature s :=
      (Physical.pkf C).sub_zsmul_eq m
    have q := (p.only i).mp (u.trans h)
    exact ⟨m,q.imp sub_eq_iff_eq_add.mp sub_eq_iff_eq_add.mp⟩
  · rintro ⟨m,rfl|rfl⟩
    · rw [(Physical.pkf C).zsmul m l,p.kl]
    · rw [(Physical.pkf C).zsmul m r,p.kr]

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

open Endpoint

/-- The energy cap and zero total turn suffice. In particular the
positions of both inflections and the exact half-period are conclusions. -/
theorem zero_turn_geometry (C : ClosedUnitFrenetCurve) {α b u v : ℝ}
    (shape : Similarity C α b u v)
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (cap : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π) :
    b=0 ∧ 0 < α ∧ Once C α (-u/α) (-v/α) ∧
    (∫ s in (0:ℝ)..C.period,|C.positionCurvature s|)=3*π ∧
    ∃ l r, Physical.Crossings C l r ∧ r=l+C.period/2 ∧
      Hit C (-u/α) (-v/α) l ∧ Hit C (-u/α) (-v/α) r ∧
      (∫ s in l..r,C.positionCurvature s)=3*π/2 := by
  obtain ⟨l,r,h⟩ := Physical.clean shape zero cap
  obtain ⟨i,j,a,d,p,q,g,o⟩ := paired C shape zero cap h.arcs
  exact ⟨i,g,o,q,l,r,h,j,a,d,p⟩

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

open Endpoint

/-- Classification under a sharp energy cap in the zero-turn sector.
The normal velocity admits translation and rotation at the outset. -/
theorem zero_turn (C : ClosedUnitFrenetCurve) {α b u v : ℝ}
    (shape : ∀ s,C.positionForce s =
      -α*C.normalSupport s-b*C.tangentSupport s+u*C.ty s-v*C.tx s)
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (cap : C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) ≤ 36*π) :
    b=0 ∧ 0 < α ∧ Once C α (-u/α) (-v/α) := by
  obtain ⟨i,p,g,_⟩ := zero_turn_geometry C shape zero cap
  exact ⟨i,p,g⟩

theorem gap (C : ClosedUnitFrenetCurve) {α b u v : ℝ}
    (shape : Similarity C α b u v)
    (zero : (∫ s in (0:ℝ)..C.period,C.positionCurvature s)=0)
    (other : b ≠ 0 ∨ ¬Once C α (-u/α) (-v/α)) :
    36*π < C.period*(∫ s in (0:ℝ)..C.period,C.positionCurvature s^2) := by
  by_contra! cap
  obtain ⟨i,_,g⟩ := zero_turn C shape zero cap
  exact other.elim (fun e => e i) (fun h => h g)

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.Physical.Crossings.only
#print axioms ClosedSimilarity.Turning.Physical.Crossings.periodic_only
#print axioms ClosedSimilarity.Turning.zero_turn_geometry
#print axioms ClosedSimilarity.Turning.zero_turn
#print axioms ClosedSimilarity.Turning.gap

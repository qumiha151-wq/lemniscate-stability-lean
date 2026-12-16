import SolitonClassification.MomentNormal
import SolitonClassification.MomentFinite

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- The five rational polynomial observations used by the finite systems. -/
def project : Fin 5 → Row :=
  ![coeff .len,coeff .rot,entry 0 .k,coeff .dx,coeff .dy]

def origin : Fin 6 → Row :=
  ![coeff .dil-1,entry 0 .x,entry 0 .y,entry 0 .tx-1,entry 0 .ty,entry 0 .v]

def pins : Set Row := {p | ∃ j, p=origin j ∨ p= -origin j}

def constraints (R : ℚ) (S : Set Row) := rows R ∪ pins ∪ S

/-- This test only uses rational moment bounds and finite linear systems
whose targets are the five entries and their sum of squares. -/
def Pass (S : Set Row) (a : Signature) : Prop :=
  ∃ R : ℚ, 0<R ∧ ∀ B : Row → ℚ, (∀ q, Size R q (B q)) →
    ∀ J : Finset (Rule R (constraints R S)), contact a ∈ level B project J

def Meets (m : Marked) (S : Set Row) : Prop := ∀ p ∈ S, 0 ≤ value m.coordinates p

theorem observation (m : Marked) (i) : value m.coordinates (project i)=m.signature i := by
  fin_cases i <;> simp [project,Marked.signature,Marked.coordinates,parameters,atTime,samples,
    Marked.travel,Marked.data,Marked.physical]

theorem pinned (m : Marked) : Meets m pins ↔ m.Anchored := by
  have e : Meets m pins ↔ ∀ j, value m.coordinates (origin j)=0 := by
    constructor
    · intro p j
      have a := p _ ⟨j,Or.inl rfl⟩
      have b := p _ ⟨j,Or.inr rfl⟩
      rw [map_neg] at b
      exact le_antisymm (by linarith) a
    · rintro h p ⟨j,rfl|rfl⟩
      · exact (h j).ge
      · rw [map_neg,h,neg_zero]
  rw [e]
  constructor
  · intro h
    constructor
    · simpa [origin,Marked.coordinates,parameters,atTime,samples,Marked.travel,
        Marked.data,Marked.physical,sub_eq_zero] using h 0
    · simpa [origin,Marked.coordinates,parameters,atTime,samples,Marked.travel,
        Marked.data,Marked.physical,sub_eq_zero] using h 1
    · simpa [origin,Marked.coordinates,parameters,atTime,samples,Marked.travel,
        Marked.data,Marked.physical,sub_eq_zero] using h 2
    · simpa [origin,Marked.coordinates,parameters,atTime,samples,Marked.travel,
        Marked.data,Marked.physical,sub_eq_zero] using h 3
    · simpa [origin,Marked.coordinates,parameters,atTime,samples,Marked.travel,
        Marked.data,Marked.physical,sub_eq_zero] using h 4
    · simpa [origin,Marked.coordinates,parameters,atTime,samples,Marked.travel,
        Marked.data,Marked.physical,sub_eq_zero] using h 5
  · intro h j
    fin_cases j <;> simp [origin,Marked.coordinates,parameters,atTime,samples,Marked.travel,
      Marked.data,Marked.physical,h.scale,h.x,h.y,h.tx,h.ty,h.stationary]

theorem pass_iff {S : Set Row} {a : Signature} :
    Pass S a ↔ ∃ m : Marked, m.Anchored ∧ m.signature=a ∧ Meets m S := by
  constructor
  · rintro ⟨R,hr,h⟩
    choose B hb using fun q : Row => has_size R q
    have g : contact a ∈ body R (constraints R S) project := by
      rw [finite_body hb hr]
      exact mem_iInter.mpr (h B hb)
    obtain ⟨x,⟨d,e⟩,v⟩ := (contact_iff hr project a).mp g
    have f : Feasible R (rows R) x := ⟨d,fun p hp => e p (Or.inl (Or.inl hp))⟩
    obtain ⟨z,l,eq⟩ := (trace_iff.mp f).decode hr
    let m := l.record
    have q : m.coordinates=x := by
      change l.record.coordinates=x
      rw [Marked.coordinates,l.original.1,l.original.2,←eq]
    refine ⟨m,(pinned m).mp (fun p hp => ?_),funext fun i => ?_,fun p hp => ?_⟩
    · rw [q]
      exact e p (Or.inl (Or.inr hp))
    · rw [←observation,q,v]
    · rw [q]
      exact e _ (Or.inr hp)
  · rintro ⟨m,d,rfl,e⟩
    obtain ⟨R,hr,h⟩ := m.loop.encode
    have f : Feasible R (rows R) m.coordinates := by
      simpa only [value_X,Marked.coordinates] using h.feasible (h.eval_eq hr)
    have c : Feasible R (constraints R S) m.coordinates := by
      refine ⟨f.1,?_⟩
      rintro p ((hp|hp)|hp)
      · exact f.2 _ hp
      · exact (pinned m).mpr d _ hp
      · exact e _ hp
    have t := (contact_iff (S:=constraints R S) hr project m.signature).mpr
      ⟨m.coordinates,c,observation m⟩
    refine ⟨R,hr,fun B hb => ?_⟩
    rw [finite_body hb hr] at t
    exact mem_iInter.mp t

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.observation
#print axioms ClosedSimilarity.ShapeMoments.pinned
#print axioms ClosedSimilarity.ShapeMoments.pass_iff

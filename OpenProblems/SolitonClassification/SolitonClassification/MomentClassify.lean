import SolitonClassification.MomentAccept
import SolitonClassification.MomentRigid

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def sameShape : Setoid Marked where
  r := Similar
  iseqv := ⟨Similar.refl,Similar.symm,Similar.trans⟩

abbrev Shapes := Quotient sameShape
abbrev Codes := {a : Signature // Allowed a}
def shape (m : Marked) : Shapes := Quotient.mk sameShape m

theorem shape_eq {m n : Marked} : shape m = shape n ↔ Similar m n :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- A code determines an actual trajectory in the canonical frame. -/
def profile (a : Codes) : Marked :=
  ((allowed_iff.mp a.property).exists).choose

theorem realization (a : Codes) :
    (profile a).Standard ∧ (profile a).signature=a.val :=
  ((allowed_iff.mp a.property).exists).choose_spec

def realize (a : Codes) := shape (profile a)

theorem realize_injective : Function.Injective realize := by
  intro a b h
  have e := (realization a).1.unique (realization b).1 (shape_eq.mp h)
  apply Subtype.ext
  rw [←(realization a).2,←(realization b).2,e]

theorem realize_surjective : Function.Surjective realize := by
  intro p
  induction p using Quotient.inductionOn with
  | _ m =>
    obtain ⟨n,s,h⟩ := m.representative
    let a : Codes := ⟨n.signature,(anchored_criterion s.toAnchored).mpr s⟩
    have e := (realization a).1.toAnchored.unique s.toAnchored (n:=n) (realization a).2
    exact ⟨a,shape_eq.mpr (e.symm ▸ h.symm)⟩

/-- Oriented direct-similarity classes, including every traversal
multiplicity. The criterion for the five parameters only uses rational
polynomials and consistency of finite systems of linear inequalities. -/
def classification : Codes ≃ Shapes :=
  Equiv.ofBijective realize ⟨realize_injective,realize_surjective⟩

theorem classification_iff (m : Marked) (a : Codes) :
    classification a=shape m ↔
      ∃ (s d : ℝ) (hd : 0<d), m.curve.period=d*(profile a).curve.period ∧
        Direct ((profile a).change s hd) m.curve :=
  shape_eq.trans (similar_iff_direct _ _)

theorem exactly_one (m : Marked) : ∃! a : Codes, Similar (profile a) m := by
  obtain ⟨a,h⟩ := classification.surjective (shape m)
  exact ⟨a,shape_eq.mp h,fun b hb => classification.injective ((shape_eq.mpr hb).trans h.symm)⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.classification
#print axioms ClosedSimilarity.ShapeMoments.classification_iff
#print axioms ClosedSimilarity.ShapeMoments.exactly_one

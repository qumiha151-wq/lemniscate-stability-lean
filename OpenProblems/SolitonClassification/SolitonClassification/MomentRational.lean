import SolitonClassification.MomentExclude
import SolitonClassification.MomentClassify

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- A condition written entirely in terms of rational arithmetic,
finite polynomial identities and comparisons on the candidate numbers. -/
def Recognized (a : Signature) (S : Set Row) :=
  ∃ R : ℚ, 0<R ∧ BallTests R (constraints R S) project a

def Admissible (a : Signature) := Criteria (Recognized a) a
abbrev Parameters := {a : Signature // Admissible a}

theorem recognized_iff (a : Signature) (S : Set Row) :
    Recognized a S ↔ Pass S a := by
  unfold Recognized Pass
  refine exists_congr fun R => and_congr_right fun hr => ?_
  rw [ball_tests_iff hr,←contact_iff hr]
  constructor
  · intro d B h
    rw [finite_body h hr] at d
    exact mem_iInter.mp d
  · intro d
    choose B h using fun p : Row => has_size R p
    rw [finite_body h hr]
    exact mem_iInter.mpr (d B h)

theorem admissible_iff (a : Signature) : Admissible a ↔ Allowed a := by
  rw [Admissible,Allowed,show Recognized a=(fun S => Pass S a) by
    exact funext fun S => propext (recognized_iff a S)]

theorem admissible_iff_unique (a : Signature) :
    Admissible a ↔ ∃! m : Marked, m.Standard ∧ m.signature=a :=
  (admissible_iff a).trans allowed_iff

def codesEquiv : Parameters ≃ Codes where
  toFun a := ⟨a.val,(admissible_iff a.val).mp a.property⟩
  invFun a := ⟨a.val,(admissible_iff a.val).mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def normalized (a : Parameters) : Marked := profile (codesEquiv a)

/-- A parameterization of all direct similarity classes by a subset
of five-dimensional space specified without reference to any curves. -/
def parametrization : Parameters ≃ Shapes := codesEquiv.trans classification

theorem normalized_spec (a : Parameters) :
    (normalized a).Standard ∧ (normalized a).signature=a.val :=
  realization (codesEquiv a)

theorem parametrization_iff (m : Marked) (a : Parameters) :
    parametrization a=shape m ↔
      ∃ (s d : ℝ) (hd : 0<d), m.curve.period=d*(normalized a).curve.period ∧
        Direct ((normalized a).change s hd) m.curve :=
  classification_iff m (codesEquiv a)

theorem unique_parameters (m : Marked) : ∃! a : Parameters, Similar (normalized a) m := by
  obtain ⟨a,h⟩ := parametrization.surjective (shape m)
  exact ⟨a,shape_eq.mp h,fun b hb => parametrization.injective ((shape_eq.mpr hb).trans h.symm)⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.admissible_iff_unique
#print axioms ClosedSimilarity.ShapeMoments.parametrization
#print axioms ClosedSimilarity.ShapeMoments.parametrization_iff
#print axioms ClosedSimilarity.ShapeMoments.unique_parameters

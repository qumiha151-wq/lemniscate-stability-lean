import SolitonClassification.MomentSameBend
import SolitonClassification.MomentEquivalence
import SolitonClassification.MomentSample

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Images

/-- This relation mentions only position, the period and the similarity.
A change of phase is allowed. Reflection and reversal are retained. -/
def Represents (a : Parameters) (c : ClosedUnitFrenetCurve) :=
  ∃ (s d : ℝ) (hd : 0<d), c.period=d*(normalized a).curve.period ∧
    Direct ((normalized a).change s hd) c

theorem represents_solve {a : Parameters} {c : ClosedUnitFrenetCurve}
    (e : Represents a c) : Solves c := by
  obtain ⟨s,d,h,_,g⟩ := e
  exact carry (m:=(normalized a).shift s h) g.curvature

theorem realized (a : Parameters) :
    SelfSimilar (normalized a).curve ∧ Represents a (normalized a).curve :=
  ⟨marked_flow _,(parametrization_iff (normalized a) a).mp rfl⟩

theorem codes_of_solutions {c : ClosedUnitFrenetCurve} (h : Solves c) :
    ∃! a : Parameters, Represents a c := by
  obtain ⟨a,b,u,v,w⟩ := h
  let m : Marked := ⟨c,a,b,u,v,w⟩
  obtain ⟨p,e⟩ := parametrization.surjective (shape m)
  exact ⟨p,(parametrization_iff m p).mp e,fun q r =>
    parametrization.injective (((parametrization_iff m q).mpr r).trans e.symm)⟩

/-- No curvature restrictions. The parameter domain has an exact
description by rational open balls and polynomial certificates.
The reconstructed solution satisfies the pure normal equation. -/
theorem all_self_similar (c : ClosedUnitFrenetCurve) :
    SelfSimilar c ↔ ∃! a : Parameters, Represents a c :=
  ⟨fun h => codes_of_solutions ((three_criteria c).2.2.mpr h),
    fun e => solves_self (represents_solve e.exists.choose_spec)⟩

theorem all_recurring (c : ClosedUnitFrenetCurve) :
    Recurs c ↔ ∃! a : Parameters, Represents a c :=
  (three_criteria c).1.symm.trans (all_self_similar c)

/-- Statements using plain five-tuples, with no quotient in the test. -/
theorem five_numbers (c : ClosedUnitFrenetCurve) :
    SelfSimilar c ↔ ∃! z : Signature, ∃ h : Admissible z, Represents ⟨z,h⟩ c := by
  rw [all_self_similar]
  constructor
  · rintro ⟨⟨z,h⟩,e,g⟩
    refine ⟨z,⟨h,e⟩,?_⟩
    rintro y ⟨k,d⟩
    exact congrArg Subtype.val (g ⟨y,k⟩ d)
  · rintro ⟨z,⟨h,e⟩,g⟩
    refine ⟨⟨z,h⟩,e,?_⟩
    rintro ⟨y,k⟩ d
    exact Subtype.ext (g y ⟨k,d⟩)

theorem uniform_reconstruction (a : Parameters) {M e : ℚ}
    (l : a.val 0≤(M:ℝ)) (p : 0<e) (n : ℕ) (hn : 0<n) :
    (∃ Z : Chart n, Checked M a.val e Z) ∧
      ∀ Z : Chart n, Checked M a.val e Z → ∀ t∈Icc (0:ℝ) 1,
        ∃ i : Fin (n+1), ∀ j, |(normalized a).travel t j-Z i j| <
          (ceiling M:ℚ)/(n:ℝ)+e := by
  obtain ⟨h,q⟩ := normalized_spec a
  rw [←q] at l ⊢
  exact ⟨checked_exists h l p n,fun _ z _ ht => chart_uniform h l z hn ht⟩

end Images

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Images.realized
#print axioms ClosedSimilarity.ShapeMoments.Images.all_self_similar
#print axioms ClosedSimilarity.ShapeMoments.Images.all_recurring
#print axioms ClosedSimilarity.ShapeMoments.Images.five_numbers
#print axioms ClosedSimilarity.ShapeMoments.Images.uniform_reconstruction

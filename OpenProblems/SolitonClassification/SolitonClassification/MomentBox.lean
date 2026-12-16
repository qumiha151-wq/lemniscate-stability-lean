import SolitonClassification.MomentCap

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {R : ℚ} {S : Set (Poly ι)}

abbrev Table (ι : Type*) := Poly ι → ℝ

/-- The closed set of all feasible moment vectors. -/
def base (R : ℚ) (S : Set (Poly ι)) : Set (Table ι) :=
  {f | ∃ L : State ι, (∀ p, f p = L p) ∧ L 1=1 ∧ Positive R S L}

theorem base_iff (f : Table ι) :
    f ∈ base R S ↔ (∀ p q, f (p+q)=f p+f q) ∧
      (∀ (r : ℚ) p, f (r • p)=(r:ℝ)*f p) ∧ f 1=1 ∧
      (∀ m, Mask R m → ∀ p, 0 ≤ f (m*(p*p))) ∧
      ∀ m, Mask R m → ∀ p ∈ S, 0 ≤ f (m*p) := by
  constructor
  · rintro ⟨L,e,a,h⟩
    refine ⟨fun p q => ?_,fun r p => ?_,(e 1).trans a,fun m hm p => ?_,fun m hm p hp => ?_⟩
    · rw [e,e,e,map_add]
    · rw [e,e,map_smul,Rat.smul_def]
    · rw [e]
      exact h.square hm p
    · rw [e]
      exact h.tests hm p hp
  · rintro ⟨add,mul,one,sq,t⟩
    let L : State ι := {
      toFun := f
      map_add' := add
      map_smul' := fun r p => by
        change f (r • p) = r • f p
        rw [mul,Rat.smul_def] }
    exact ⟨L,fun _ => rfl,one,⟨fun {m} => sq m,fun {m} => t m⟩⟩

theorem base_closed (R : ℚ) (S : Set (Poly ι)) : IsClosed (base R S) := by
  change IsClosed {f : Table ι | f ∈ base R S}
  simp only [base_iff, ofPred_and, ofPred_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
  all_goals first | exact isClosed_eq (by fun_prop) (by fun_prop)
                  | exact isClosed_le continuous_const (by fun_prop)

theorem base_compact (hr : 0<R) (S : Set (Poly ι)) : IsCompact (base R S) := by
  choose A _ bd using fun p : Poly ι => cap hr p
  have compact := isCompact_univ_pi
    (fun p => isCompact_Icc (a:=-((A p):ℝ)) (b:=((A p):ℝ)))
  apply compact.of_isClosed_subset (base_closed R S)
  rintro f ⟨L,e,h,d⟩ p _
  rw [e]
  exact abs_le.mp (by simpa [h] using bd p S L d)

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.base_iff
#print axioms ClosedSimilarity.ShapeMoments.base_compact

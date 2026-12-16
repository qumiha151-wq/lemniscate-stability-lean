import SolitonClassification.MomentBox

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {R : ℚ}

/-- Finite derivations of rational coordinate bounds. No optimization
or knowledge of the solution set enters the choice of a bound. -/
inductive Size (R : ℚ) : Poly ι → ℚ → Prop
  | number (q : ℚ) : Size R (C q) |q|
  | add {p q A B} : Size R p A → Size R q B → Size R (p+q) (A+B)
  | mul {p A} (i : ι) : Size R p A → Size R (p*X i) (R*A)

theorem has_size (R : ℚ) (p : Poly ι) : ∃ A, Size R p A := by
  induction p using MvPolynomial.induction_on with
  | C q => exact ⟨_,.number q⟩
  | add p q hp hq => exact ⟨_,.add hp.choose_spec hq.choose_spec⟩
  | mul_X p i hp => exact ⟨_,.mul i hp.choose_spec⟩

theorem Size.bound {p : Poly ι} {A : ℚ} (e : Size R p A) (hr : 0<R) :
    0 ≤ A ∧ ∀ S : Set (Poly ι), ∀ L : State ι, Positive R S L →
        |L p| ≤ (A:ℝ)*L 1 := by
  induction e with
  | number q =>
    refine ⟨abs_nonneg _,fun S L h => ?_⟩
    rw [const_mass,abs_mul,abs_of_nonneg h.mass_nonneg,Rat.cast_abs]
  | @add p q A B _ _ hp hq =>
    obtain ⟨a,fa⟩ := hp
    obtain ⟨b,fb⟩ := hq
    refine ⟨add_nonneg a b,fun S L h => ?_⟩
    rw [map_add,Rat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (fa S L h) (fb S L h))
  | @mul p A i _ hp =>
    obtain ⟨a,fa⟩ := hp
    refine ⟨mul_nonneg hr.le a,fun S L h => ?_⟩
    have r : 0 < (R:ℝ) := by exact_mod_cast hr
    rw [variable_times hr,abs_mul,abs_of_pos r,Rat.cast_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ r.le
    have plus := h.biased (e:=C R+X i) hr (fun hm => .plus i hm)
    have minus := h.biased (e:=C R-X i) hr (fun hm => .minus i hm)
    apply (abs_sub _ _).trans
    apply (add_le_add (fa S _ plus) (fa S _ minus)).trans
    rw [←mul_add,←split_biased hr,LinearMap.sub_apply,add_sub_cancel]

def box (B : Poly ι → ℚ) :=
  (univ : Set (Poly ι)).pi (fun p => Icc (-((B p):ℝ)) ((B p):ℝ))

theorem box_compact (B : Poly ι → ℚ) : IsCompact (box B) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem base_in_box {B : Poly ι → ℚ} (d : ∀ p, Size R p (B p)) (hr : 0<R)
    (S : Set (Poly ι)) : base R S ⊆ box B := by
  rintro f ⟨L,e,one,pos⟩ p _
  have h := ((d p).bound hr).2 S L pos
  rw [one,mul_one,←e] at h
  exact abs_le.mp h

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.has_size
#print axioms ClosedSimilarity.ShapeMoments.Size.bound
#print axioms ClosedSimilarity.ShapeMoments.base_in_box

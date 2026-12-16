import SolitonClassification.MomentSplit

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {R : ℚ} {S : Set (Poly ι)} {L : State ι}

theorem variable_times (hr : 0<R) (L : State ι) (i : ι) (p : Poly ι) :
    L (p*X i) = (R:ℝ) * (biased R (C R + X i) L p - biased R (C R - X i) L p) := by
  have pos : 0<(R:ℝ) := by exact_mod_cast hr
  rw [biased_apply,biased_apply,add_mul,sub_mul,map_add,map_sub]
  field_simp
  ring

/-- There is a rational bound for every moment. It depends only on the
polynomial and the radius of the box. -/
theorem cap (hr : 0<R) (p : Poly ι) :
    ∃ A : ℚ, 0 ≤ A ∧ ∀ S : Set (Poly ι), ∀ L : State ι, Positive R S L →
        |L p| ≤ (A:ℝ)*L 1 := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨|q|,abs_nonneg _,fun S L h => ?_⟩
    rw [const_mass,abs_mul,abs_of_nonneg h.mass_nonneg,Rat.cast_abs]
  | add p q hp hq =>
    obtain ⟨A,a,fa⟩ := hp
    obtain ⟨B,b,fb⟩ := hq
    refine ⟨A+B,add_nonneg a b,fun S L h => ?_⟩
    rw [map_add,Rat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (fa S L h) (fb S L h))
  | mul_X p i hp =>
    obtain ⟨A,a,fa⟩ := hp
    refine ⟨R*A,mul_nonneg hr.le a,fun S L h => ?_⟩
    have r : 0 < (R:ℝ) := by exact_mod_cast hr
    rw [variable_times hr,abs_mul,abs_of_pos r,Rat.cast_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ r.le
    have plus := h.biased (e:=C R+X i) hr (fun hm => .plus i hm)
    have minus := h.biased (e:=C R-X i) hr (fun hm => .minus i hm)
    apply (abs_sub _ _).trans
    apply (add_le_add (fa S _ plus) (fa S _ minus)).trans
    rw [←mul_add,←split_biased hr,LinearMap.sub_apply,add_sub_cancel]

theorem Positive.zero_of_mass_zero (hr : 0<R) (h : Positive R S L)
    (z : L 1=0) (p : Poly ι) : L p=0 := by
  obtain ⟨A,_,u⟩ := cap hr p
  have r := u S L h
  simpa [z,abs_nonpos_iff] using r

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.cap
#print axioms ClosedSimilarity.ShapeMoments.Positive.zero_of_mass_zero

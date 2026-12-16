import SolitonClassification.MomentCone

noncomputable section
open MvPolynomial
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {R : ℚ} {S : Set (Poly ι)} {L : State ι}

/-- Split a state by the two nonnegative linear factors at a single
coordinate. The split preserves every localized inequality. -/
def biased (R : ℚ) (e : Poly ι) (L : State ι) : State ι :=
  ((2*R)⁻¹:ℚ) • (L.comp (LinearMap.mulLeft ℚ e))

theorem biased_apply (R : ℚ) (e : Poly ι) (L : State ι) (p : Poly ι) :
    biased R e L p = (2*(R:ℝ))⁻¹ * L (e*p) := by
  simp [biased,Rat.smul_def]

theorem Positive.biased {e : Poly ι} (h : Positive R S L) (hr : 0<R)
    (step : ∀ {m}, Mask R m → Mask R (m*e)) :
    Positive R S (biased R e L) where
  square := by
    intro m hm p
    rw [biased_apply,←mul_assoc e, mul_comm e m]
    exact mul_nonneg (by positivity) (h.square (step hm) p)
  tests := by
    intro m hm p hp
    rw [biased_apply,←mul_assoc e, mul_comm e m]
    exact mul_nonneg (by positivity) (h.tests (step hm) _ hp)

theorem split_biased (hr : 0<R) (L : State ι) (i : ι) :
    L - biased R (C R + X i) L = biased R (C R - X i) L := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hr
  apply LinearMap.ext
  intro p
  rw [LinearMap.sub_apply,biased_apply,biased_apply,add_mul,sub_mul,map_add,map_sub,scalar_const]
  field_simp
  ring

theorem Pure.mul_X (h : Pure R S L) (hr : 0<R) (i : ι) (p : Poly ι) :
    L (p*X i) = L p * L (X i) := by
  have a := h.toPositive.biased (e:=C R + X i) hr (fun hm => .plus i hm)
  have b := h.toPositive.biased (e:=C R - X i) hr (fun hm => .minus i hm)
  rw [←split_biased hr] at b
  have c := h.ray _ a b p
  rw [biased_apply,biased_apply,add_mul,mul_one,map_add,map_add,const_mass,h.mass,
    mul_one,scalar_const] at c
  have hp : 0 < (R:ℝ) := by exact_mod_cast hr
  field_simp at c
  rw [mul_comm p]
  linarith

theorem Pure.eval_eq (h : Pure R S L) (hr : 0<R) :
    L = value (fun i => L (X i)) := by
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => rw [value_C,const_mass,h.mass,mul_one]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [h.mul_X hr, value_mul, value_X, hp]

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Pure.mul_X
#print axioms ClosedSimilarity.ShapeMoments.Pure.eval_eq

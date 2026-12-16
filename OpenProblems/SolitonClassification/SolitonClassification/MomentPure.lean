import SolitonClassification.MomentSplit

noncomputable section
open MvPolynomial
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {R : ℚ} {S : Set (Poly ι)} {L : State ι}

private theorem over_reals (f : ℝ → ℝ) (c : Continuous f)
    (h : ∀ q : ℚ, 0 ≤ f q) (t : ℝ) : 0 ≤ f t :=
  Rat.denseRange_cast.induction_on (p:=fun z => 0 ≤ f z) t (isClosed_le continuous_const c) h

theorem Positive.disc (h : Positive R S L) (p : Poly ι) (t : ℝ) :
    0 ≤ L (p*p) - 2*t*L p + t^2*L 1 := by
  apply over_reals (fun z => L (p*p) - 2*z*L p + z^2*L 1) (by fun_prop) _ t
  intro q
  have a := h.sq (p-C q)
  rw [sub_mul,mul_sub,mul_sub,mul_comm p (C q),map_sub,map_sub,map_sub,
    scalar_const,scalar_const,const_mass] at a
  linarith

/-- Scalar second-moment inequality for a subprobability. -/
theorem Positive.variance (h : Positive R S L) (one : L 1 ≤ 1) (p : Poly ι) :
    (L p)^2 ≤ L (p*p) := by
  have a := h.disc p (L p)
  have b := mul_le_mul_of_nonneg_left one (sq_nonneg (L p))
  linarith

theorem Feasible.pure {x : ι → ℝ} (h : Feasible R S x) :
    Pure R S (value x) := by
  refine ⟨h.positive,value_one x,?_⟩
  intro L hL d p
  have one : L 1 ≤ 1 := by
    have u:=d.mass_nonneg
    rw [LinearMap.sub_apply,value_one] at u
    exact sub_nonneg.mp u
  have aux (q : ℚ) :
      0 ≤ (value x p - (q:ℝ))^2 - (L p - (q:ℝ)*L 1)^2 := by
    have a := hL.variance one (p - C q)
    have b := d.sq (p-C q)
    rw [LinearMap.sub_apply,value_mul,map_sub,value_C] at b
    rw [map_sub,const_mass] at a
    rw [sq]
    exact sub_nonneg.mpr (le_trans a (sub_nonneg.mp b))
  have r := over_reals (fun t => (value x p - t)^2 - (L p - t * L 1)^2)
    (by fun_prop) aux (value x p)
  have z : (L p - value x p * L 1)^2 ≤ 0 := by
    simpa using r
  have z' := sq_eq_zero_iff.mp (le_antisymm z (sq_nonneg _))
  rw [mul_comm]
  exact sub_eq_zero.mp z'

theorem pure_iff (hr : 0<R) :
    Pure R S L ↔ ∃ x, Feasible R S x ∧ L=value x := by
  constructor
  · intro h
    exact ⟨_,h.feasible (h.eval_eq hr),h.eval_eq hr⟩
  · rintro ⟨x,h,rfl⟩
    exact h.pure

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Feasible.pure
#print axioms ClosedSimilarity.ShapeMoments.pure_iff

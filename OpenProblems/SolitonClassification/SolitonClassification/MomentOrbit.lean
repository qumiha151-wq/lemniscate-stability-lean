import SolitonClassification.MomentAffine

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Direct similarity in arclength coordinates. The two periods count
the same number of traversals. The position formula is proved separately. -/
def Similar (m n : Marked) : Prop :=
  ∃ (s d : ℝ), 0<d ∧ n.curve.period=d*m.curve.period ∧
    ∀ t, n.curve.k t=m.curve.k (old s d t)/d

namespace Similar
variable {m n p : Marked}

theorem refl (m : Marked) : Similar m m :=
  ⟨0,1,one_pos,by rw [one_mul],fun t => by simp [old]⟩

theorem symm (h : Similar m n) : Similar n m := by
  obtain ⟨s,d,r,a,k⟩ := h
  refine ⟨-s*d,d⁻¹,inv_pos.mpr r,?_,fun t => ?_⟩
  · rw [a,inv_mul_cancel_left₀ r.ne']
  · have q : old s d (old (-s*d) d⁻¹ t)=t := by
      simp only [old,div_inv_eq_mul]
      field_simp
      ring
    rw [k,q,div_inv_eq_mul,div_mul_cancel₀ _ r.ne']

theorem trans (h : Similar m n) (l : Similar n p) : Similar m p := by
  obtain ⟨s,d,r,a,k⟩ := h
  obtain ⟨u,e,q,b,g⟩ := l
  refine ⟨old s d u,e*d,mul_pos q r,?_,fun t => ?_⟩
  · rw [b,a,mul_assoc]
  · have w : old s d (old u e t)=old (old s d u) (e*d) t := by
      simp only [old]
      ring
    rw [g,k,w]
    ring

theorem same {m n : Marked} (e : m.curve=n.curve) : Similar m n :=
  ⟨0,1,one_pos,by rw [one_mul,e],fun t => by simp [old,e]⟩

theorem shift (m : Marked) (s : ℝ) {d : ℝ} (hd : 0<d) :
    Similar m (m.shift s hd) := ⟨s,d,hd,rfl,fun _ => rfl⟩

end Similar

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Similar.symm
#print axioms ClosedSimilarity.ShapeMoments.Similar.trans

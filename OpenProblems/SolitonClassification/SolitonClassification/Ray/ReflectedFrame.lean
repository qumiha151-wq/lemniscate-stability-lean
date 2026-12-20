import SolitonClassification.Ray.ReflectionUniqueness

/-! # The global real lift and the reflected moving frame -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Shot

variable (x : Shot)

theorem reverse_turn {s : ℝ} (a : x.v s = 0) (b : x.G s = 0) (t : ℝ) :
    x.θ (s+t) + x.θ (s-t) = 2*x.θ s := by
  let f (r : ℝ) := x.θ (s+r)+x.θ (s-r)
  have d (r : ℝ) : HasDerivAt f 0 r := by
    have h := hasDerivAt_id' r
    apply (((x.turn _).comp r (h.const_add s)).add ((x.turn _).comp r (h.const_sub s))).congr_deriv
    rw [(x.reflection a b r).1]
    ring
  have g := is_const_of_deriv_eq_zero (f := f) (fun r => (d r).differentiableAt)
    (fun r => (d r).deriv) t 0
  simpa only [f,add_zero,sub_zero,two_mul] using g

theorem mirror {s : ℝ} (a : x.v s = 0) (b : x.G s = 0) (t : ℝ) :
    x.k (2*s-t) = x.k t ∧ x.v (2*s-t) = -x.v t ∧ x.F (2*s-t) = x.F t ∧
    x.G (2*s-t) = -x.G t ∧ x.θ (2*s-t) = 2*x.θ s - x.θ t := by
  have l := x.reflection a b (s-t)
  have j := x.reverse_turn a b (s-t)
  rw [show s+(s-t) = 2*s-t by ring,sub_sub_cancel] at l j
  exact ⟨l.1,l.2.1,l.2.2.1,l.2.2.2,eq_sub_of_add_eq j⟩

theorem reflect_plane {s : ℝ} (a : x.v s = 0) (b : x.G s = 0)
    (u : spin (2*x.θ s) = 1) (t : ℝ) :
    x.T (2*s-t) = conj (x.T t) ∧ x.X (2*s-t) = -conj (x.X t) ∧ x.S (2*s-t) = conj (x.S t) := by
  obtain ⟨k,v,f,g,y⟩ := x.mirror a b t
  have i : x.T (2*s-t) = conj (x.T t) := by
    change spin (x.θ (2*s-t)) = conj (spin (x.θ t))
    rw [y,sub_eq_add_neg,spin_add,u,one_mul,spin_eq,spin_eq]
    simp only [cos_neg,sin_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  refine ⟨i,?_,?_⟩
  · rw [X,X,g,f,i]
    simp
    ring
  · rw [S,S,k,v,i]
    simp only [map_div₀,map_add,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_I,map_ofNat,Complex.ofReal_neg]
    ring

end Shot

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.mirror
#print axioms ClosedSimilarity.Limits.Ray.Shot.reflect_plane

import SolitonClassification.Ray.EntrySize

/-! # The initial curvature faces enter opposite halves of the growing cone -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem Jet.same_sign {z : Jet} {σ e : ℝ} (one : σ^2 = 1) (p : 0 < e)
    (a : e ≤ σ*z.a) (b : 0 ≤ σ*z.b) (c : 0 ≤ σ*z.c) :
    0 < σ*z.u ∧ e^2/2 ≤ z.P := by
  have v : e ≤ σ*z.u := by unfold Jet.u; linarith only [a,b,c]
  have d : e^2 ≤ z.A := by
    have l := pow_le_pow_left₀ p.le v 2
    rwa [mul_pow,one,one_mul] at l
  have r (x y : ℝ) (i : 0 ≤ σ*x) (j : 0 ≤ σ*y) : 0 ≤ x*y := by
    have l := mul_nonneg i j
    rwa [mul_mul_mul_comm,← sq,one,one_mul] at l
  have w := p.le.trans a
  have t : z.Z ≤ 2*z.A := by
    unfold Jet.Z Jet.A Jet.u
    linarith only [r _ _ w b,r _ _ w c,r _ _ b c]
  exact ⟨p.trans_le v,by unfold Jet.P; linarith only [t,d,z.A0]⟩

namespace Bench

variable {L a m q : ℝ} (b : Bench L a m q)
include b

theorem enter {x : Shot} (n : Near x (L^3) m) {σ : ℝ} (one : σ^2 = 1)
    (initial : σ*x.k 0 = a) (f : |x.F 0| ≤ a/1000) :
    0 < σ*(x.jet L).u ∧ (a/2/L)^2/2 ≤ (x.jet L).P := by
  have y : 0 < L := by linarith [b.base]
  have p := b.launch.pos
  obtain ⟨k,v,w⟩ := b.launch.c_face n one initial f
  apply Jet.same_sign one (by positivity : 0 < a/2/L)
  · simp only [Shot.jet,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (k _ (right_mem_Icc.mpr (by positivity))).le y.le
  · simp only [Shot.jet,← mul_div_assoc]
    exact div_nonneg v.le (sq_nonneg _)
  · simp only [Shot.jet,← mul_div_assoc]
    exact div_nonneg w.le (by positivity)

end Bench

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Jet.same_sign
#print axioms ClosedSimilarity.Limits.Ray.Bench.enter

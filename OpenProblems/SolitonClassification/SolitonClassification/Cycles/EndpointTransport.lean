import SolitonClassification.Cycles.SecantAtScale

/-! # Smooth endpoint families transport secants through changing wave counts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror
namespace Discrete

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × E → Family.Data E} {p : ℕ → P} {a : P}
    {j : ℕ → Index} {z : E} {x y : ℕ → E}

theorem from_endpoint (s : ContDiffAt ℝ ∞ F (a,z))
    (u : Tendsto p atTop (𝓝 a)) (v : Tendsto j atTop (𝓝 ⊤))
    (l : Tendsto x atTop (𝓝 z)) (k : Tendsto y atTop (𝓝 z)) :
    Carries (linearPart F (a,z) ⊤) (fun n => x n-y n)
      (fun n => F (p n,x n) (j n)-F (p n,y n) (j n)) := by
  intro φ i c d h
  have b : Tendsto (fun n => c n • ((p (φ n),x (φ n))-(p (φ n),y (φ n))))
      atTop (𝓝 (0,d)) := by
    simpa only [Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero] using
      (tendsto_const_nhds (x:=(0:P))).prodMk_nhds h
  exact (secant (s.hasStrictFDerivAt (by simp)) ((u.prodMk_nhds l).comp i)
    ((u.prodMk_nhds k).comp i) b).eval (v.comp i)

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.from_endpoint

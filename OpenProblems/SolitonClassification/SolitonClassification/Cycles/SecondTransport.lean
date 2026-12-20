import SolitonClassification.Cycles.QuadraticLimit

/-! # Second-order data for maps with moving parameters -/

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

structure Quadratic (G : ℕ → E → E) (z : E) (A : E →L[ℝ] E) (B : E → E) : Prop where
  first : Linearizes G z A
  scale : ∀ (t : ℝ) (v : E), B (t • v)=t^2 • B v
  second : ∀ {x h : ℕ → E} {c : ℕ → ℝ} {v : E},
    Tendsto x atTop (𝓝 z) → Tendsto h atTop (𝓝 0) →
    Tendsto (fun n => c n • h n) atTop (𝓝 v) →
    Tendsto (fun n => c n^2 • centered (G n) (x n) (h n) 1) atTop (𝓝 (B v))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × E → Family.Data E} {p : ℕ → P} {a : P}
    {j : ℕ → Index} {z : E}

def secondPart (F : P × E → Family.Data E) (a : P) (z v : E) :=
  curvature F (a,z) (0,v) ⊤

theorem endpoint_quadratic (s : ContDiffAt ℝ ∞ F (a,z))
    (u : Tendsto p atTop (𝓝 a)) (l : Tendsto j atTop (𝓝 ⊤)) (q : ℕ → E) :
    Quadratic (shifted F p j q) z (linearPart F (a,z) ⊤) (secondPart F a z) := by
  refine ⟨shifted_linearizes s u l q,?_,?_⟩
  · intro r v
    rw [secondPart,show ((0:P),r • v)=r • ((0:P),v) by simp [Prod.smul_mk],
      curvature_scale]
    rfl
  intro x h c v i k w
  have f : Tendsto (fun n => c n • ((0:P),h n)) atTop (𝓝 ((0:P),v)) := by
    simpa only [Prod.smul_mk,smul_zero] using (tendsto_const_nhds (x:=(0:P))).prodMk_nhds w
  have b := (centered_limit s (u.prodMk_nhds i)
    ((tendsto_const_nhds (x:=(0:P))).prodMk_nhds k) f).eval l
  simpa only [centered,one_smul,Prod.mk_sub_mk,Prod.mk_add_mk,sub_zero,add_zero,
    shifted,pairDiff,sub_sub_sub_cancel_right,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply] using! b

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.endpoint_quadratic

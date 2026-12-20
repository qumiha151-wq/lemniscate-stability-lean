import SolitonClassification.Cycles.UnipotentTransport

/-! # A fractional wave offset is read from the endpoint mismatch -/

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

variable {A : E →L[ℝ] E}

/-- A single map advances each column of orbit samples. Its linear part at the
    limiting sample controls magnified differences between the columns. -/
def Linearizes (G : ℕ → E → E) (z : E) (A : E →L[ℝ] E) :=
  ∀ {x y : ℕ → E}, Tendsto x atTop (𝓝 z) → Tendsto y atTop (𝓝 z) →
    Carries A (fun n => x n-y n) (fun n => G n (x n)-G n (y n))

theorem fractional [ProperSpace E] {d r : ℕ} {x : ℕ → ℕ → E} {G : ℕ → E → E}
    {c : ℕ → ℝ} {z v : E}
    (s : Unipotent A) (h : 0<d) (l : Linearizes G z A)
    (a : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 z))
    (e : ∀ i, ∀ᶠ n in atTop, G n (x n i)=x n (i+1)) (j : A v=v)
    (w : Tendsto (fun n => c n • (x n d-x n 0)) atTop (𝓝 ((r:ℝ) • v))) :
    Tendsto (fun n => c n • (x n 1-x n 0)) atTop (𝓝 ((r/(d:ℝ)) • v)) := by
  refine inc_limit s h (x:=x) ?_ (by rw [map_smul,j]) ?_
  · intro i
    apply (l (a (i+1)) (a i)).congr
    filter_upwards [e (i+1),e i] with n u b
    simp only [u,b,inc]
  rwa [smul_smul,mul_div_cancel₀ _ (by positivity : (d:ℝ)≠0)]

theorem tangent_fixed {x y : ℕ → E} {G : ℕ → E → E} {c : ℕ → ℝ} {z v : E}
    (l : Linearizes G z A) (a : Tendsto x atTop (𝓝 z)) (b : Tendsto y atTop (𝓝 z))
    (m : Tendsto (fun n => c n • (y n-x n)) atTop (𝓝 v))
    (k : Tendsto (fun n => c n • (G n (y n)-G n (x n))) atTop (𝓝 v)) : A v=v :=
  tendsto_nhds_unique ((l b a).apply m) k

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.fractional
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.tangent_fixed

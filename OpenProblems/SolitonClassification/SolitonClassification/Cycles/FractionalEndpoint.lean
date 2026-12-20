import SolitonClassification.Cycles.FractionalTurn

/-! # Lifted endpoints with common angle translations -/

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
    {j : ℕ → Index} {z v : E} {c : ℕ → ℝ} {w : ℕ → E} {b : E}

def shifted (F : P × E → Family.Data E) (p : ℕ → P) (j : ℕ → Index)
    (w : ℕ → E) (n : ℕ) (x : E) := F (p n,x) (j n)-w n

theorem shifted_linearizes (s : ContDiffAt ℝ ∞ F (a,z))
    (u : Tendsto p atTop (𝓝 a)) (l : Tendsto j atTop (𝓝 ⊤)) (q : ℕ → E) :
    Linearizes (shifted F p j q) z (linearPart F (a,z) ⊤) := by
  intro x y i k
  simpa only [shifted,sub_sub_sub_cancel_right] using from_endpoint s u l i k

theorem shifted_fraction [ProperSpace E] {d r : ℕ} {x : ℕ → ℕ → E}
    (s : ContDiffAt ℝ ∞ F (a,z)) (u : Tendsto p atTop (𝓝 a))
    (l : Tendsto j atTop (𝓝 ⊤)) (k : Tendsto w atTop (𝓝 b))
    (f : F (a,z) ⊤-b=z) (t : Unipotent (linearPart F (a,z) ⊤)) (h : 0<d)
    (m : Tendsto (fun n => x n 0) atTop (𝓝 z))
    (e : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 z) →
      ∀ᶠ n in atTop, F (p n,x n i) (j n)-w n=x n (i+1))
    (g : linearPart F (a,z) ⊤ v=v)
    (y : Tendsto (fun n => c n • (x n d-x n 0)) atTop (𝓝 ((r:ℝ) • v))) :
    Tendsto (fun n => c n • (x n 1-x n 0)) atTop (𝓝 ((r/(d:ℝ)) • v)) := by
  have a' (i : ℕ) : Tendsto (fun n => x n i) atTop (𝓝 z) := by
    induction i with
    | zero => exact m
    | succ i ih =>
      have o := (((s.continuousAt.tendsto.comp (u.prodMk_nhds ih)).eval l).sub k)
      rw [f] at o
      exact o.congr' (e i ih)
  exact fractional t h (shifted_linearizes s u l w) a' (fun i => e i (a' i)) g y

end Discrete

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.Discrete.shifted_fraction

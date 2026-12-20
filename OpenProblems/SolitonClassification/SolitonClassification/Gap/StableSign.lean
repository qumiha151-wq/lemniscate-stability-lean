import SolitonClassification.Gap.RawMass

/-! # The signed impulse limit after a single selection of orientation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

structure Aligned (s : ℕ → Support) (k : ℝ)  : Prop extends Regime s where
  square : k^2=3*γ
  base : Tendsto (fun n => (s n).impulse 0/(s n).ν) atTop (𝓝 k)

namespace Regime
variable {s : ℕ → Support} (a : Regime s)
include a

theorem aligned {e : ℝ} (p : ∀ n, (s n).sig=e) : Aligned s (e*√(3*γ)) := by
  refine ⟨a,?_,?_⟩
  · have h : e^2=1 := by
      rw [←p 0]
      rcases (s 0).sign with v|v <;> norm_num [v]
    rw [mul_pow,h,one_mul,sq_sqrt (mul_pos (by norm_num) γ_pos).le]
  · refine ((a.magnitude (fun _ => 0)).const_mul e).congr fun n => ?_
    rw [←p n,abs_div,abs_of_pos (s n).νp,Support.impulse,abs_mul,
      abs_of_pos ((a.directed n).wp _),←(a.directed n).orient]
    rcases (s n).sign with i|i <;> simp [i,neg_div]

end Regime

namespace Aligned
variable {s : ℕ → Support} {k : ℝ} (a : Aligned s k)
include a

theorem nonzero : k≠0 := by
  have h : 0<k^2 := a.square.symm ▸ (mul_pos (by norm_num) γ_pos)
  exact fun q => by simp [q] at h

theorem value (t : ℕ → ℝ) :
    Tendsto (fun n => (s n).impulse (t n)/(s n).ν) atTop (𝓝 k) :=
  tends_by_sub (a.impulse_diff t (fun _ => 0)) a.base

theorem raw (t : ℕ → ℝ) : Tendsto (fun n => (s n).j (t n)) atTop (𝓝 k) :=
  tends_by_sub (a.j_error t) (a.value t)

end Aligned

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.Regime.aligned
#print axioms ClosedSimilarity.Limits.Selected.Gap.Aligned.raw

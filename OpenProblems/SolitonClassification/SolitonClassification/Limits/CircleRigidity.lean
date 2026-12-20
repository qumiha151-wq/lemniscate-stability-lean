import SolitonClassification.Limits.SmallDefects

/-! # All bounded half-return sequences with a circular limit are eventually single-cycle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (g : ∀ n, (p n).circuit.slow.Chart)

include a e

theorem circle_exclusion {u : ℕ → ℝ} {L δ : ℝ} (d : 0<δ) (v : ∀ n, δ≤(p n).minimumStress)
    (c : ratio Y=1) (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n)) (j : ∀ n, HalfReturn (p n) (u n))
    (r : ∀ n, ¬(p n).TwoRoots) (k : ∀ n, (p n).slow.Chart) : False := by
  obtain ⟨q,h,m⟩ := a.circle_near e c b l
  choose n w using fun t => (p t).runs (b t) (k t)
  have i : Phased.Near (fun t => Phased.path (p t) (k t)) (Phased.circle q) :=
    fun ε z => (m ε z).mono fun t s x => s ((k t).time x)
  exact Response.no_multiple h a.rate_infinite i (fun t => Profile.multiple (w t) (r t))
    (a.period_from_counts e c l w) (Profile.perturbation_limit d v a.high)
    (fun t => (Profile.both (k t) (w t) (j t) q).1)
    (fun t => (Profile.both (k t) (w t) (j t) q).2)

theorem circle_rigidity {u : ℕ → ℝ} {L : ℝ} (c : ratio Y=1)
    (l : Tendsto u atTop (𝓝 L)) (b : ∀ n, (p n).SupportLap (u n))
    (j : ∀ n, HalfReturn (p n) (u n)) : ∀ᶠ n in atTop, (p n).TwoRoots := by
  by_contra r
  have d := a.minimum_support_limit e l b
  rw [c,one_pow] at d
  have z : (0:ℝ)<1/2 := by norm_num
  obtain ⟨R,f⟩ := high_chart z
  obtain ⟨φ,i,k⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp r).and_eventually ((a.high.eventually (eventually_ge_atTop R)).and
      (d.eventually_const_lt (by norm_num : (1:ℝ)/2<1))))
  exact (a.extract i).circle_exclusion e z (fun n => (k n).2.2.le) c
    (l.comp i.tendsto_atTop) (fun _ => b _) (fun _ => j _) (fun n => (k n).1)
    (fun n => Classical.choice (f _ (k n).2.1 (k n).2.2.le))

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.circle_exclusion
#print axioms ClosedSimilarity.Limits.Convergence.circle_rigidity

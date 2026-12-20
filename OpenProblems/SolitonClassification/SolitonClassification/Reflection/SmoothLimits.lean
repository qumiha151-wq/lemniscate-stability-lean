import SolitonClassification.Reflection.JoinedFamily

/-! # A compactified family remains compatible after differentiating in the real parameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Compatible (f : ℕ → ℝ → E) (y : ℝ → E) (a : ℝ) :=
  ∃ F : ℝ → Data E, (∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ F t ∧ y t=F t ⊤) ∧
    ∀ᶠ x in near a, f x.1 x.2=F x.2 x.1

theorem differentiating {F : ℝ → Data E} {t : ℝ} (h : ContDiffAt ℝ ∞ F t) :
    ContDiffAt ℝ ∞ (deriv F) t ∧
    ∀ n : Index, deriv (fun r => F r n) t=deriv F t n := by
  have v : ContDiffAt ℝ ∞ (fderiv ℝ F) t := h.fderiv_right (by simp)
  refine ⟨v.clm_apply contDiffAt_const,fun n => ?_⟩
  have p := h.differentiableAt (by simp)
  have d := (ContinuousMap.evalCLM ℝ n (M:=E)).hasFDerivAt.comp t p.hasFDerivAt
  exact d.hasDerivAt.deriv

theorem Compatible.diff {f : ℕ → ℝ → E} {y : ℝ → E} {a : ℝ} (h : Compatible f y a) :
    Compatible (fun j => deriv (f j)) (deriv y) a := by
  obtain ⟨F,c,v⟩ := h
  refine ⟨deriv F,?_,?_⟩
  · filter_upwards [c.eventually_nhds] with t u
    have k : y =ᶠ[𝓝 t] fun z => F z ⊤ := u.mono fun _ l => l.2
    have j := differentiating u.self_of_nhds.1
    exact ⟨j.1,k.deriv_eq.trans (j.2 _)⟩
  filter_upwards [localize (W:=fun j t => f j t=F t j) v,tendsto_snd.eventually c] with x b w
  have k : f x.1 =ᶠ[𝓝 x.2] fun z => F z x.1 := b
  exact k.deriv_eq.trans ((differentiating w.1).2 _)

end Series

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Series.Compatible.diff

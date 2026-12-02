import SolitonClassification.RegularRootCurvature
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open Complex Set Filter Polynomial
open scoped Topology BigOperators Polynomial
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.AlgebraicRoot
open MeromorphicCurvature

def fiberPolynomial {n : ℕ} (A : Fin n → ℂ → ℂ) (z : ℂ) : Polynomial ℂ :=
  X^n+∑i,C (A i z)*X^(i:ℕ)

theorem eval_fiber {n : ℕ} (A : Fin n → ℂ → ℂ) (z w : ℂ) :
    (fiberPolynomial A z).eval w=w^n+∑i,A i z*w^(i:ℕ) := by
  simp [fiberPolynomial,Polynomial.eval_finsetSum]

theorem ordinary_monic_fibers {B : Set ℂ} {n : ℕ} (pos : 0<n) (A : Fin n → ℂ → ℂ)
    (regular : ∀z∉B,∀i,AnalyticAt ℂ (A i) z)
    (simple : ∀z∉B,∀w,(fiberPolynomial A z).eval w=0 → (fiberPolynomial A z).derivative.eval w≠0) :
    RegularRootEquation B (fun p=>(fiberPolynomial A p.1).eval p.2) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z good w
    simp_rw [eval_fiber]
    have coeff (i : Fin n) : AnalyticAt ℂ (fun p : ℂ × ℂ => A i p.1) (z,w) :=
      (regular z good i).comp analyticAt_fst
    have snd : AnalyticAt ℂ (Prod.snd : ℂ × ℂ → ℂ) (z,w) := analyticAt_snd
    exact (snd.pow n).add (Finset.analyticAt_fun_sum _ (fun i _=>(coeff i).mul (snd.pow (i:ℕ))))
  · intro z good w root
    exact (fiberPolynomial A z).deriv (x:=w) ▸ simple z good w root
  · intro z good
    have nz : fiberPolynomial A z≠0 := by
      intro h
      have bad := simple z good 0 (by simp [h])
      simp [h] at bad
    exact Polynomial.finite_setOfPred_isRoot nz
  · intro z good
    let bound := fun y=>max 1 (∑i,‖A i y‖)
    have bc : ContinuousAt bound z := continuousAt_const.max
      (tendsto_finsetSum Finset.univ (fun i _=>(regular z good i).continuousAt.norm.tendsto))
    refine ⟨bound z+1,by dsimp [bound];positivity,?_⟩
    filter_upwards [bc.eventually_lt_const (lt_add_one (bound z))] with y hy
    intro w zero
    exact (ComplexStress.monic_root_bound pos (fun i=>A i y) ((eval_fiber A y w).symm.trans zero)).trans hy.le

theorem global_trace_of_simple_monic {a b L : ℝ} (P : PeriodicSupportProfile a b L) (hL : 0<L)
    {B : Set ℂ} (closed : IsClosed B)
    (discrete : ∀x∈B,∃r:ℝ,0<r ∧ ∀z∈Metric.ball x r,z≠x → z∉B)
    {n : ℕ} (pos : 0<n) (A : Fin n → ℂ → ℂ) (regular : ∀z∉B,∀i,AnalyticAt ℂ (A i) z)
    (simple : ∀z∉B,∀w,(fiberPolynomial A z).eval w=0 → (fiberPolynomial A z).derivative.eval w≠0)
    {t : ℝ} (good : (t:ℂ)∉B) (seed : ∀ᶠ (s:ℝ) in 𝓝 t,(fiberPolynomial A (s:ℂ)).eval (P.k s:ℂ)=0) :
    GlobalMeromorphicTrace P.k :=
  real_trace_of_regular_equation P hL closed discrete (ordinary_monic_fibers pos A regular simple) good seed

end ClosedSimilarity.AlgebraicRoot
#print axioms ClosedSimilarity.AlgebraicRoot.global_trace_of_simple_monic

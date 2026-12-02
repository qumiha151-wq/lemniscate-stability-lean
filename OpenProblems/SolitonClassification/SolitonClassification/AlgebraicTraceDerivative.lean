import SolitonClassification.AlgebraicProfileClassification
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
open Complex Set Filter Polynomial
open scoped Topology Polynomial
namespace ClosedSimilarity.AlgebraicContinuation

private theorem algebraic_eval (u : Ultrafilter ℝ) {k : ℝ → ℂ}
    (alg : IsAlgebraic (coeffField u) (Germ.ofFun k : Ultra u)) (P : Rep[X]) :
    IsAlgebraic (coeffField u) (Germ.ofFun (realValue P k) : Ultra u) := by
  rw [trace_eval]
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [eval₂_add]
    exact (hp.isIntegral.add hq.isIntegral).isAlgebraic
  | monomial n a =>
    rw [eval₂_monomial]
    have h : IsAlgebraic (coeffField u) (trace u a) := isAlgebraic_algebraMap (coeff u a)
    exact (h.isIntegral.mul (alg.isIntegral.pow n)).isAlgebraic

/-- The part of a differentiated polynomial evaluation due to variation
of the meromorphic coefficients belongs to the algebraic extension. -/
private theorem coefficient_term (u : Ultrafilter ℝ) {s : ℝ} (lim : (u:Filter ℝ) ≤ 𝓝[≠] s)
    {k : ℝ → ℂ} (ak : ∀x, AnalyticAt ℝ k x)
    (alg : IsAlgebraic (coeffField u) (Germ.ofFun k : Ultra u)) (P : Rep[X]) :
    ∃ N : ℝ → ℂ, IsAlgebraic (coeffField u) (Germ.ofFun N : Ultra u) ∧
      ∀ᶠ x in (u:Filter ℝ), HasDerivAt (realValue P k)
        (N x + realValue P.derivative k x * deriv k x) x := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨M,aM,dM⟩:=hp
    obtain ⟨N,aN,dN⟩:=hq
    refine ⟨fun t=>M t+N t,(aM.isIntegral.add aN.isIntegral).isAlgebraic,?_⟩
    filter_upwards [dM,dN] with x hm hn
    have eq : realValue (P+Q) k = realValue P k + realValue Q k := funext fun _ => by simp [realValue,fiber]
    rw [eq]
    apply (hm.add hn).congr_deriv
    simp [realValue,fiber]
    ring
  | monomial n a =>
    let A : Rep := ⟨deriv a.1,fun z hz => (a.2 z hz).deriv⟩
    let N := fun t : ℝ => A.1 (t:ℂ)*k t^n
    have al : IsAlgebraic (coeffField u) (trace u A) := isAlgebraic_algebraMap (coeff u A)
    refine ⟨N,(al.isIntegral.mul (alg.isIntegral.pow n)).isAlgebraic,?_⟩
    have reg : ∀ᶠ x : ℝ in (u:Filter ℝ),AnalyticAt ℂ a.1 (x:ℂ) :=
      (CurvatureContinuation.real_axis_punctured s).mono_left lim |>.eventually
        (a.2 (s:ℂ) (mem_univ _)).eventually_analyticAt
    filter_upwards [reg] with x h
    have eq : realValue (monomial n a) k = fun t:ℝ=>a.1 (t:ℂ)*k t^n := funext fun t=>by
      simp [realValue,fiber,evalRep]
    rw [eq]
    apply (h.differentiableAt.hasDerivAt.comp_ofReal.mul ((ak x).differentiableAt.hasDerivAt.pow n)).congr_deriv
    simp [N,A,realValue,fiber,evalRep,Polynomial.derivative_monomial]
    ring

/-- The germ of the real derivative of an analytic function algebraic over
the meromorphic coefficient field is again algebraic over that field. -/
theorem derivative_algebraic_over_meromorphic (u : Ultrafilter ℝ) {s : ℝ}
    (lim : (u:Filter ℝ) ≤ 𝓝[≠] s) {k : ℝ → ℂ} (ak : ∀x, AnalyticAt ℝ k x)
    (alg : IsAlgebraic (coeffField u) (Germ.ofFun k : Ultra u)) :
    IsAlgebraic (coeffField u) (Germ.ofFun (deriv k) : Ultra u) := by
  obtain ⟨n,_,A,sep,root⟩:=pick_monic u k alg
  let P:=monicForm A
  let D : Ultra u := Germ.ofFun (realValue P.derivative k)
  have az := algebraic_eval u alg P.derivative
  have ar : aeval (Germ.ofFun k : Ultra u) (P.map (coeff u))=0 := (germ_aeval u P k).trans root
  have nz : D≠0 := by
    have hs:=sep.eval₂_derivative_ne_zero (algebraMap (coeffField u) (Ultra u))
      (show eval₂ (algebraMap (coeffField u) (Ultra u)) (Germ.ofFun k) (P.map (coeff u))=0 from ar)
    change aeval (Germ.ofFun k : Ultra u) (P.map (coeff u)).derivative≠0 at hs
    rwa [derivative_map,germ_aeval] at hs
  obtain ⟨N,aN,dN⟩:=coefficient_term u lim ak alg P
  have localZero := eventually_nhdsNE_eventually_nhds_iff.mpr (eq_on_real_of_germ u lim ak root)
  have value : (Germ.ofFun N : Ultra u) + D * Germ.ofFun (deriv k) = 0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [dN,localZero.filter_mono lim] with x dx eq
    exact dx.unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq eq)
  have calcD : (Germ.ofFun (deriv k) : Ultra u) = -Germ.ofFun N/D := by
    apply (eq_div_iff nz).mpr
    linear_combination value
  rw [calcD]
  exact (aN.isIntegral.neg.mul (az.isIntegral.inv)).isAlgebraic

end ClosedSimilarity.AlgebraicContinuation
#print axioms ClosedSimilarity.AlgebraicContinuation.derivative_algebraic_over_meromorphic

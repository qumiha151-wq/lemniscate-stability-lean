import SolitonClassification.MeromorphicRootPolynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Complex Set Filter Polynomial
open scoped Topology BigOperators Polynomial
namespace ClosedSimilarity.AlgebraicContinuation

theorem eq_on_real_of_germ (u:Ultrafilter ℝ) {s:ℝ} (lim:(u:Filter ℝ) ≤ 𝓝[≠] s)
    {k:ℝ→ℂ} (ak:∀t,AnalyticAt ℝ k t) {P:Rep[X]}
    (zero:(Germ.ofFun (realValue P k):Ultra u)=0) :
    ∀ᶠ t in 𝓝[≠] s,realValue P k t=0 := by
  have ma : MeromorphicAt (realValue P k) s := by
    clear zero
    induction P using Polynomial.induction_on' with
    | add P Q hp hq =>
      have functions : realValue (P+Q) k=realValue P k+realValue Q k := funext (fun _=>by simp [realValue,fiber])
      exact functions ▸ hp.add hq
    | monomial n a =>
      have cf := (a.2 (s:ℂ) (mem_univ _)).comp_analyticAt (g:=((↑):ℝ→ℂ)) (Complex.ofRealCLM.analyticAt s)
      have functions : realValue (monomial n a) k=(a.1 ∘ ((↑):ℝ→ℂ))*k^n :=
        funext (fun _=>by simp [realValue,fiber,evalRep,Function.comp_def])
      rw [functions]
      exact cf.mul ((ak s).meromorphicAt.pow n)
  have h : ∀ᶠ t:ℝ in (u:Filter ℝ),realValue P k t=0 := Germ.coe_eq.mp zero
  exact (ma.frequently_eq_iff_eventuallyEq analyticAt_const.meromorphicAt).mp (h.frequently.filter_mono lim)

theorem generic_simple_of_coprime (u:Ultrafilter ℝ) {s:ℝ} (lim:(u:Filter ℝ) ≤ 𝓝[≠] s)
    {P:Rep[X]} (h:(P.map (coeff u)).Separable) :
    ∀ᶠ z in codiscrete ℂ,(fiber P z).Separable := by
  obtain ⟨U,V,bez⟩:=h
  obtain ⟨U',rfl⟩ := Polynomial.map_surjective (coeff u) (coeff_surj u) U
  obtain ⟨V',rfl⟩ := Polynomial.map_surjective (coeff u) (coeff_surj u) V
  have ident : (U'*P+V'*P.derivative).map (coeff u)=(1:Rep[X]).map (coeff u) := by
    simpa only [Polynomial.map_add,Polynomial.map_mul,←Polynomial.derivative_map,Polynomial.map_one] using bez
  filter_upwards [generic_polynomial_eq u lim ident] with z hz
  exact ⟨fiber U' z,fiber V' z,by simpa [fiber,Polynomial.derivative_map] using hz⟩


theorem pick_monic (u:Ultrafilter ℝ) (k:ℝ→ℂ) (alg:IsAlgebraic (coeffField u) (Germ.ofFun k:Ultra u)) :
    ∃n:ℕ,0<n ∧ ∃A:Fin n→Rep,
      ((monicForm A).map (coeff u)).Separable ∧ (Germ.ofFun (realValue (monicForm A) k):Ultra u)=0 := by
  let y : Ultra u := Germ.ofFun k
  have integral : IsIntegral (coeffField u) y := alg.isIntegral
  let q : Polynomial (coeffField u) := minpoly (coeffField u) y
  choose A hA using fun i:Fin q.natDegree=>coeff_surj u (q.coeff i)
  have mapped : (monicForm A).map (coeff u)=q := by
    rw [monicForm_map]
    simp_rw [hA]
    exact monicForm_coeff (minpoly.monic integral)
  refine ⟨q.natDegree,minpoly.natDegree_pos integral,A,?_,?_⟩
  · rw [mapped]
    exact (minpoly.irreducible integral).separable
  · rw [←germ_aeval,mapped]
    exact minpoly.aeval _ y

end ClosedSimilarity.AlgebraicContinuation


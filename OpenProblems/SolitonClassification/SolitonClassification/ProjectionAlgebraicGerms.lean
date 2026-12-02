import SolitonClassification.AlgebraicProfileClassification

noncomputable section
open Set Complex Filter Polynomial
open scoped Topology Polynomial BigOperators
namespace ClosedSimilarity.AlgebraicContinuation

theorem algebraicTrace_of_field_germ {u : Ultrafilter ℝ} {s : ℝ}
    (lim : (u:Filter ℝ) ≤ 𝓝[≠] s) (g : ℝ → ℝ)
    (alg : IsAlgebraic (coeffField u) (Germ.ofFun (fun x => (g x:ℂ)) : Ultra u)) :
    AlgebraicTrace g := by
  obtain ⟨n,_,A,_,zero⟩ := pick_monic u _ alg
  have lc : (monicForm A).coeff n = 1 := by
    simp [monicForm,finsetSum_coeff,fun i:Fin n => i.isLt.ne']
  refine ⟨monicForm A,⟨n,0,?_,?_⟩,s,(Germ.coe_eq.mp zero).frequently.filter_mono lim⟩
  · rw [lc]
    exact analyticAt_const
  · rw [lc]
    exact one_ne_zero

theorem AlgebraicTrace.exists_algebraic_germ {g : ℝ → ℝ} (h : AlgebraicTrace g) :
    ∃(u : Ultrafilter ℝ) (s : ℝ), (u:Filter ℝ) ≤ 𝓝[≠] s ∧
      IsAlgebraic (coeffField u) (Germ.ofFun (fun x => (g x:ℂ)) : Ultra u) := by
  obtain ⟨P,nz,s,seed⟩ := h
  obtain ⟨u,lim,eq⟩ := seed_ultrafilter (Z:={t:ℝ|realValue P (fun x => (g x:ℂ)) t=0}) seed
  exact ⟨u,s,lim,algebraic_on_seed u lim _ P nz eq⟩

end ClosedSimilarity.AlgebraicContinuation
#print axioms ClosedSimilarity.AlgebraicContinuation.algebraicTrace_of_field_germ

import SolitonClassification.MeromorphicMinimalLift

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Complex Set Filter Polynomial
open scoped Topology BigOperators Polynomial
namespace ClosedSimilarity.AlgebraicContinuation

theorem good_monic_seed (u:Ultrafilter ℝ) {s:ℝ} (lim:(u:Filter ℝ) ≤ 𝓝[≠] s)
    {k:ℝ→ℂ} (ak:∀t,AnalyticAt ℝ k t) {n:ℕ} (A:Fin n→Rep)
    (simple:((monicForm A).map (coeff u)).Separable)
    (zero:(Germ.ofFun (realValue (monicForm A) k):Ultra u)=0) :
    ∃B:Set ℂ, IsClosed B ∧ IsDiscrete B ∧
      (∀z∉B, (∀i,AnalyticAt ℂ (A i).1 z) ∧ (fiber (monicForm A) z).Separable) ∧
      ∃t:ℝ,(t:ℂ)∉B ∧ ∀ᶠ r in 𝓝 t,realValue (monicForm A) k r=0 := by
  let S:Set ℂ := {z| (∀i,AnalyticAt ℂ (A i).1 z) ∧ (fiber (monicForm A) z).Separable}
  have generic : ∀ᶠ z in codiscrete ℂ,(fiber (monicForm A) z).Separable := generic_simple_of_coprime u lim simple
  have coefficients (i:Fin n) : ∀ᶠ z in codiscrete ℂ,AnalyticAt ℂ (A i).1 z :=
    MeromorphicOn.eventually_codiscreteWithin_analyticAt _ (A i).2
  have good : S∈codiscrete ℂ := (eventually_all.mpr coefficients).and generic
  obtain ⟨op,disc⟩:=mem_codiscrete'.mp good
  have punct : S∈𝓝[≠] (s:ℂ) := by
    simpa only [compl_univ,union_empty] using (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp good (s:ℂ) (mem_univ _))
  have starts := (CurvatureContinuation.real_axis_punctured s).eventually punct
  have agrees := eventually_nhdsNE_eventually_nhds_iff.mpr (eq_on_real_of_germ u lim ak zero)
  obtain ⟨t,ht,seed⟩ := (starts.and agrees).exists
  exact ⟨Sᶜ,op.isClosed_compl,disc,fun _ hz=>not_not.mp hz,t,fun h=>h ht,seed⟩

theorem algebraic_on_seed (u:Ultrafilter ℝ) {s:ℝ} (lim:(u:Filter ℝ) ≤ 𝓝[≠] s)
    (k:ℝ→ℂ) (P:Rep[X]) (nonzero:∃i:ℕ,∃z:ℂ,AnalyticAt ℂ (P.coeff i).1 z ∧ (P.coeff i).1 z≠0)
    (eq:∀ᶠ t:ℝ in (u:Filter ℝ),realValue P k t=0) : IsAlgebraic (coeffField u) (Germ.ofFun k:Ultra u) := by
  obtain ⟨i,z,hr,hn⟩:=nonzero
  refine ⟨P.map (coeff u),generic_nontrivial u lim hr hn,?_⟩
  rw [germ_aeval]
  exact Germ.coe_eq.mpr eq

theorem seed_ultrafilter {s:ℝ} {Z:Set ℝ} (seed:∃ᶠ t in 𝓝[≠] s,t∈Z) :
    ∃u:Ultrafilter ℝ,(u:Filter ℝ)≤𝓝[≠] s ∧ Z∈(u:Filter ℝ) := by
  have : NeBot (𝓝[≠] s ⊓ 𝓟 Z) := frequently_iff_neBot.mp seed
  let u:=Ultrafilter.of (𝓝[≠] s ⊓ 𝓟 Z)
  have below : (u:Filter ℝ)≤𝓝[≠] s ⊓ 𝓟 Z := Ultrafilter.of_le _
  exact ⟨u,below.trans inf_le_left,(below.trans inf_le_right) (mem_principal_self Z)⟩

/-- A multiple root or a pole of a coefficient can be put in a closed discrete exceptional set.
The physical branch has an ordinary real starting germ for the resulting separable equation. -/
theorem minimal_relation {k:ℝ→ℂ} (ak:∀t,AnalyticAt ℝ k t) (P:Rep[X])
    (nonzero:∃i:ℕ,∃z:ℂ,AnalyticAt ℂ (P.coeff i).1 z ∧ (P.coeff i).1 z≠0)
    {s:ℝ} (seed:∃ᶠ t in 𝓝[≠] s,realValue P k t=0) :
    ∃n:ℕ,0<n ∧ ∃A:Fin n→Rep,∃B:Set ℂ, IsClosed B ∧ IsDiscrete B ∧
      (∀z∉B, (∀i,AnalyticAt ℂ (A i).1 z) ∧ (fiber (monicForm A) z).Separable) ∧
      ∃t:ℝ,(t:ℂ)∉B ∧ ∀ᶠ r in 𝓝 t,realValue (monicForm A) k r=0 := by
  obtain ⟨u,lim,eq⟩:=seed_ultrafilter (Z:={t:ℝ|realValue P k t=0}) seed
  obtain ⟨n,hn,A,separable,zero⟩:=pick_monic u k (algebraic_on_seed u lim k P nonzero eq)
  exact ⟨n,hn,A,good_monic_seed u lim ak A separable zero⟩

#print axioms minimal_relation
end ClosedSimilarity.AlgebraicContinuation


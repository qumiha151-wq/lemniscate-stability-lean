import SolitonClassification.MeromorphicRealAccumulation
import SolitonClassification.CountableCurvatureClassification

noncomputable section
open Complex Filter Set
open scoped Topology BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.MeromorphicCurvature

/-- The physical trace satisfies a monic polynomial with entire coefficients
at real arclengths accumulating at one finite point. -/
def EntireIntegralTrace (k : ℝ→ℝ) : Prop :=
  ∃(n : ℕ) (A : Fin n→ℂ→ℂ),0<n ∧ (∀i x,AnalyticAt ℂ (A i) x) ∧
    ∃r : ℝ,∃ᶠ t in 𝓝[≠] r,(k t:ℂ)^n+∑i,A i (t:ℂ)*(k t:ℂ)^(i:ℕ)=0

private theorem factor_reciprocal {q : ℂ} (nq : q≠0) {n : ℕ} (A : Fin n→ℂ) :
    (1+∑i,A i*q⁻¹^(n-(i:ℕ)))*q^n=q^n+∑i,A i*q^(i:ℕ) := by
  rw [add_mul,one_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have expo : q^n=q^(n-(i:ℕ))*q^(i:ℕ) := by rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt i.isLt)]
  calc A i*q⁻¹^(n-(i:ℕ))*q^n =
      A i*(q^(n-(i:ℕ)))⁻¹*(q^(n-(i:ℕ))*q^(i:ℕ)) := by rw [inv_pow,←expo]
    _ = A i*q^(i:ℕ) := by field_simp

/-- A normalized meromorphic root of a monic equation with analytic local
coefficients cannot have a pole at the center. -/
theorem analytic_of_monic_germ {f : ℂ→ℂ} {x : ℂ} (nf : MeromorphicNFAt f x)
    {n : ℕ} {A : Fin n→ℂ→ℂ} (coeff : ∀i,ContinuousAt (A i) x)
    (law : ∀ᶠ z in 𝓝[≠] x,f z^n+∑i,A i z*f z^(i:ℕ)=0) : AnalyticAt ℂ f x := by
  apply nf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  by_contra! pole
  have far := tendsto_cobounded_of_meromorphicOrderAt_neg pole
  have invlim : Tendsto (fun z=>(f z)⁻¹) (𝓝[≠] x) (𝓝 0) := tendsto_inv₀_cobounded.comp far
  have nz : ∀ᶠ z in 𝓝[≠] x,f z≠0 :=
    ((tendsto_norm_atTop_iff_cobounded.mpr far).eventually_gt_atTop 0).mono (fun _ h=>norm_pos_iff.mp h)
  let J:=fun z=>1+∑i,A i z*(f z)⁻¹^(n-(i:ℕ))
  have term (i : Fin n) : Tendsto (fun z=>A i z*(f z)⁻¹^(n-(i:ℕ))) (𝓝[≠] x) (𝓝 0) := by
    have pos : n-(i:ℕ)≠0 := Nat.sub_ne_zero_of_lt i.isLt
    have ct : Tendsto (A i) (𝓝[≠] x) (𝓝 (A i x)) := (coeff i).continuousWithinAt
    simpa only [zero_pow pos,mul_zero] using ct.mul (invlim.pow (n-(i:ℕ)))
  have one : Tendsto J (𝓝[≠] x) (𝓝 (1:ℂ)) := by
    simpa [J] using (tendsto_const_nhds (x:=(1:ℂ))).add (tendsto_finsetSum Finset.univ (fun i _=>term i))
  have van : J =ᶠ[𝓝[≠] x] fun _=>0 := by
    filter_upwards [law,nz] with z hz ne
    exact (mul_eq_zero.mp ((factor_reciprocal ne (fun i=>A i z)).trans hz)).resolve_right (pow_ne_zero _ ne)
  have zero : Tendsto J (𝓝[≠] x) (𝓝 (0:ℂ)) := tendsto_const_nhds.congr' van.symm
  exact one_ne_zero (tendsto_nhds_unique one zero)

theorem global_trace_integral_is_entire {k : ℝ→ℝ} (traceH : GlobalMeromorphicTrace k)
    (integral : EntireIntegralTrace k) :
    ∃f : ℂ→ℂ,Differentiable ℂ f ∧ ∀s : ℝ,f (s:ℂ)=(k s:ℂ) := by
  obtain ⟨f,nf,_,rep⟩:=traceH.normalized
  obtain ⟨n,A,_,an,r,law⟩:=integral
  let H:=fun z=>f z^n+∑i,A i z*f z^(i:ℕ)
  have mer (x : ℂ) : MeromorphicAt H x := by
    dsimp only [H]
    have hf : MeromorphicAt f x := (nf x).meromorphicAt
    have ha (i : Fin n) : MeromorphicAt (A i) x := (an i x).meromorphicAt
    fun_prop (disch := assumption)
  have zeros (x : ℂ) := meromorphic_identity_of_real_accumulation mer
    ⟨r,by simpa only [H,rep] using law⟩ x
  exact ⟨f,fun x=>(analytic_of_monic_germ (nf x) (fun i=>(an i x).continuousAt) (zeros x)).differentiableAt,rep⟩

end ClosedSimilarity.MeromorphicCurvature
#print axioms ClosedSimilarity.MeromorphicCurvature.global_trace_integral_is_entire


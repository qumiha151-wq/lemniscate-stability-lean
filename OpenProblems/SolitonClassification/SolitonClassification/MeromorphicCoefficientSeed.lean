import SolitonClassification.MeromorphicMinimalRelation

noncomputable section
open Complex Set Filter Polynomial
open scoped Topology Polynomial BigOperators
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.AlgebraicContinuation

def inputPolynomial {n:ℕ} (D:Rep) (A:Fin n→Rep) : Rep[X] :=
  C D*X^n+∑i,C (A i)*X^(i:ℕ)

theorem leading_input {n:ℕ} (D:Rep) (A:Fin n→Rep) : (inputPolynomial D A).coeff n=D := by
  simp [inputPolynomial,finsetSum_coeff,fun i:Fin n=>i.isLt.ne']

theorem input_value {n:ℕ} (D:Rep) (A:Fin n→Rep) (k:ℝ→ℂ) (t:ℝ) :
    realValue (inputPolynomial D A) k t=D.1 t*k t^n+∑i,(A i).1 t*k t^(i:ℕ) := by
  simp [inputPolynomial,realValue,fiber,Polynomial.map_sum,Polynomial.eval_finsetSum,evalRep]

theorem fiber_monicForm {n:ℕ} (A:Fin n→Rep) (z:ℂ) :
    fiber (monicForm A) z=monicForm (fun i=>(A i).1 z) := monicForm_map (evalRep z) _

theorem monic_value {n:ℕ} (A:Fin n→ℂ) (w:ℂ) : (monicForm A).eval w=w^n+∑i,A i*w^(i:ℕ) := by
  simp [monicForm,Polynomial.eval_finsetSum]

/-- A nontrivial relation with meromorphic coefficients on accumulating real arclengths gives
a monic equation with holomorphic coefficients and simple fibers off a closed discrete set. -/
theorem monic_simple_equation {n:ℕ} (C:ℂ→ℂ) (A:Fin n→ℂ→ℂ)
    (mC:MeromorphicOn C univ) (mA:∀i,MeromorphicOn (A i) univ)
    (nonzero:∃z,AnalyticAt ℂ C z ∧ C z≠0)
    (k:ℝ→ℂ) (ak:∀s,AnalyticAt ℝ k s) {s:ℝ}
    (relation:∃ᶠ t:ℝ in 𝓝[≠] s,C (t:ℂ)*k t^n+∑i,A i (t:ℂ)*k t^(i:ℕ)=0) :
    ∃d:ℕ,0<d ∧ ∃H:Fin d→ℂ→ℂ,(∀i,MeromorphicOn (H i) univ) ∧ ∃B:Set ℂ, IsClosed B ∧ IsDiscrete B ∧
      (∀z∉B,(∀i,AnalyticAt ℂ (H i) z) ∧ (monicForm (fun i=>H i z)).Separable) ∧
      ∃t:ℝ,(t:ℂ)∉B ∧ ∀ᶠ r:ℝ in 𝓝 t,k r^d+∑i,H i (r:ℂ)*k r^(i:ℕ)=0 := by
  let L:Rep := ⟨C,mC⟩
  let F (i:Fin n):Rep := ⟨A i,mA i⟩
  obtain ⟨z,az,nz⟩:=nonzero
  have nc : ∃i:ℕ,∃z:ℂ,AnalyticAt ℂ ((inputPolynomial L F).coeff i).1 z ∧
      ((inputPolynomial L F).coeff i).1 z≠0 := ⟨n,z,by rw [leading_input];exact ⟨az,nz⟩⟩
  have seed : ∃ᶠ t in 𝓝[≠] s,realValue (inputPolynomial L F) k t=0 := by
    simpa only [input_value,L,F] using relation
  obtain ⟨d,hd,H,B,closed,discrete,ordinary,t,ht,localSeed⟩:=minimal_relation ak _ nc seed
  refine ⟨d,hd,fun i=>(H i).1,fun i=>(H i).2,B,closed,discrete,?_,t,ht,?_⟩
  · simpa only [fiber_monicForm] using ordinary
  · simpa only [realValue,fiber_monicForm,monic_value] using localSeed

#print axioms monic_simple_equation
end ClosedSimilarity.AlgebraicContinuation


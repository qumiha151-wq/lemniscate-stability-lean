import SolitonClassification.MonicRootCurvature
import SolitonClassification.MeromorphicRootPolynomial

noncomputable section
open Complex Set Filter Polynomial
open scoped Topology BigOperators Polynomial
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.AlgebraicContinuation
open MeromorphicCurvature AlgebraicRoot

/-- Some coefficient is genuinely nonzero as a meromorphic germ. The relation only needs to
hold at real arclengths accumulating at one finite real parameter. -/
def AlgebraicTrace (k : ℝ → ℝ) : Prop :=
  ∃P : Rep[X], (∃i : ℕ, ∃z : ℂ, AnalyticAt ℂ (P.coeff i).1 z ∧ (P.coeff i).1 z≠0) ∧
    ∃s : ℝ, ∃ᶠ (t:ℝ) in 𝓝[≠] s, realValue P (fun r=>(k r:ℂ)) t=0

theorem discrete_ball {B : Set ℂ} (disc : IsDiscrete B) (x : ℂ) (hx : x∈B) :
    ∃r:ℝ, 0<r ∧ ∀z∈Metric.ball x r,z≠x → z∉B := by
  obtain ⟨U,op,inter⟩:=isDiscrete_iff_forall_mem_exists_isOpen.mp disc x hx
  have xin : x∈U ∩ B := inter ▸ mem_singleton x
  obtain ⟨r,rp,small⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds xin.1)
  refine ⟨r,rp,fun z hz nx bad=>nx ?_⟩
  exact (show z∈U ∩ B from ⟨small hz,bad⟩) |> fun h=>show z∈({x}:Set ℂ) from inter ▸ h

theorem algebraic_of_global {k : ℝ → ℝ} (h : GlobalMeromorphicTrace k) : AlgebraicTrace k := by
  obtain ⟨f,mer,_,rep⟩:=h
  let a : Rep := ⟨f,mer.meromorphicOn⟩
  let P : Rep[X] := X-C a
  refine ⟨P,⟨1,0,?_,?_⟩,0,?_⟩
  · simp [P]
    change AnalyticAt ℂ (fun _:ℂ=>(1:ℂ)) 0
    exact analyticAt_const
  · simp [P]
  · exact (Eventually.of_forall (fun t:ℝ=>by simp [realValue,fiber,P,evalRep,a,rep])).frequently

end ClosedSimilarity.AlgebraicContinuation

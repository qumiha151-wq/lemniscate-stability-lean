import SolitonClassification.LogarithmicGermDichotomy

noncomputable section
open Set Filter Function Complex
open scoped Topology
namespace ClosedSimilarity.CurvatureContinuation

/-- An injective orbit of logarithmic germs gives a countable family of distinct
ordinary arclength germs at the same complex base point, all admissible in the
given germ family and all solving the physical scalar equation. -/
theorem LogCurvatureBranch.distinct_base_germs {A a b x R} (L:LogCurvatureBranch A a b x R)
    {z:ℂ} (hz:z∈logDisk R) (inj:Injective (L.turnGerms z)) :
    ∃g:ℕ→ℂ→ℂ,(∀n,A.admits (x+Complex.exp z) (g n) ∧
      ((fun t:ℂ=>L.value (t+(n:ℂ)*turn))=ᶠ[𝓝 z] fun t=>g n (x+Complex.exp t)) ∧
      (MeromorphicCurvature.ordinaryResidual a b (g n)=ᶠ[𝓝[≠] (x+Complex.exp z)] fun _=>0)) ∧
      Injective (fun n:ℕ=>(Germ.ofFun (g n):Germ (𝓝 (x+Complex.exp z)) ℂ)) := by
  classical
  have provide (n:ℕ) := L.chart _ ((shift_mem_logDisk R z n).mpr hz)
  choose g admitted localRep equation using provide
  have proj (t:ℂ) (n:ℕ) : x+Complex.exp (t+(n:ℂ)*turn)=x+Complex.exp t := by
    rw [Complex.exp_add,exp_nat_turn,mul_one]
  have liftRep (n:ℕ) : (fun t:ℂ=>L.value (t+(n:ℂ)*turn))=ᶠ[𝓝 z] fun t=>g n (x+Complex.exp t) := by
    have ct:ContinuousAt (fun t:ℂ=>t+(n:ℂ)*turn) z := by fun_prop
    filter_upwards [ct.tendsto.eventually (localRep n)] with t ht
    simpa only [proj t n] using ht
  refine ⟨g,fun n=>⟨proj z n ▸ admitted n,liftRep n,proj z n ▸ equation n⟩,?_⟩
  intro i j same
  apply inj
  apply Germ.coe_eq.mpr
  have ct:ContinuousAt (fun t:ℂ=>x+Complex.exp t) z := by fun_prop
  have eq:(fun t:ℂ=>g i (x+Complex.exp t))=ᶠ[𝓝 z] fun t:ℂ=>g j (x+Complex.exp t) :=
    ct.tendsto.eventually (Germ.coe_eq.mp same)
  exact (liftRep i).trans (eq.trans (liftRep j).symm)

#print axioms LogCurvatureBranch.distinct_base_germs
end ClosedSimilarity.CurvatureContinuation


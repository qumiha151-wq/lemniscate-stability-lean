import LengthGrowth.ActualFlow.RadialWienerRadius
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace LengthGrowth.RadialWiener

def denominatorTerms : List JetTerm := [
  ⟨9,1,0,0,0,0⟩,
  ⟨4,0,2,0,0,0⟩,
  ⟨36,2,0,0,0,0⟩,
  ⟨28,1,2,0,0,0⟩,
  ⟨84,3,0,0,0,0⟩,
  ⟨6,0,4,0,0,0⟩,
  ⟨84,2,2,0,0,0⟩,
  ⟨126,4,0,0,0,0⟩,
  ⟨30,1,4,0,0,0⟩,
  ⟨140,3,2,0,0,0⟩,
  ⟨126,5,0,0,0,0⟩,
  ⟨4,0,6,0,0,0⟩,
  ⟨60,2,4,0,0,0⟩,
  ⟨140,4,2,0,0,0⟩,
  ⟨84,6,0,0,0,0⟩,
  ⟨12,1,6,0,0,0⟩,
  ⟨60,3,4,0,0,0⟩,
  ⟨84,5,2,0,0,0⟩,
  ⟨36,7,0,0,0,0⟩,
  ⟨1,0,8,0,0,0⟩,
  ⟨12,2,6,0,0,0⟩,
  ⟨30,4,4,0,0,0⟩,
  ⟨28,6,2,0,0,0⟩,
  ⟨9,8,0,0,0,0⟩,
  ⟨1,1,8,0,0,0⟩,
  ⟨4,3,6,0,0,0⟩,
  ⟨6,5,4,0,0,0⟩,
  ⟨4,7,2,0,0,0⟩,
  ⟨1,9,0,0,0,0⟩]

def polynomialMajorant (offset : ℕ) (terms : List JetTerm) : ℚ :=
  (terms.map (fun e => (e.coefficient.natAbs : ℚ) * (e.degree:ℚ)^2 * (1/8:ℚ)^(e.degree-offset))).sum

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem numerator_budget : polynomialMajorant 2 jetTerms ≤ 3072 := by
  norm_num [polynomialMajorant,jetTerms,JetTerm.degree]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem denominator_budget : polynomialMajorant 1 denominatorTerms ≤ 128 := by
  norm_num [polynomialMajorant,denominatorTerms,JetTerm.degree]

theorem denominator_orders : denominatorTerms.all (fun e=>decide (1≤e.degree ∧ e.excess=0))=true := by decide

theorem polynomial_denominator (h p q c d : ℝ) :
    (denominatorTerms.map (fun e => e.value h p q c d)).sum =
      (1+h)*(speedSq (1+h) p)^4-1 := by
  unfold denominatorTerms
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,JetTerm.value]
  unfold speedSq
  ring

theorem rational_force_identity (h p q c d : ℝ) (positive : 0 < 1+h) :
    2 * (1 + (denominatorTerms.map (fun e => e.value h p q c d)).sum) *
        (radialRhs h p q c d - (-d-(5/2)*q-2*h)) =
        (jetTerms.map (fun e => e.value h p q c d)).sum := by
  rw [polynomial_denominator,jet_expansion _ _ _ _ _ positive]
  have W : speedSq (1+h) p ≠ 0 := by unfold speedSq;positivity
  field_simp [positive.ne',W]
  ring

def JetTerm.orders (e : JetTerm) : List ℕ :=
  List.replicate e.angularHeight 0 ++ List.replicate e.slope 1 ++ List.replicate e.second 2 ++
  List.replicate e.third 3 ++ List.replicate e.fourth 4

@[simp] theorem JetTerm.orders_length (e : JetTerm) : e.orders.length=e.degree := by
  simp [JetTerm.orders,JetTerm.degree,Nat.add_assoc]

theorem JetTerm.orders_excess (e : JetTerm) : (∑i : Fin e.orders.length,(e.orders[i.val]-1))=e.excess := by
  rw [Fin.sum_univ_fun_getElem e.orders (fun i => i-1)]
  simp [JetTerm.orders,JetTerm.excess,List.map_replicate]
  omega

theorem JetTerm.orders_product (e : JetTerm) (J : ℕ → ℂ) :
    (∏i : Fin e.orders.length,J e.orders[i.val]) =
      J 0^e.angularHeight * J 1^e.slope * J 2^e.second * J 3^e.third * J 4^e.fourth := by
  rw [Fin.prod_univ_fun_getElem]
  simp [JetTerm.orders,List.map_replicate,mul_assoc]

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.rational_force_identity
#print axioms LengthGrowth.RadialWiener.numerator_budget


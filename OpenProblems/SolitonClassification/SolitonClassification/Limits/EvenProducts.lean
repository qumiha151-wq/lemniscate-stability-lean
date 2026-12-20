import SolitonClassification.Limits.PhasePair

/-! # Only powers of u and one mixed moment remain in the even block -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem pair_UU (i j : ℕ) :
    pair (U*u^i) (U*u^j)=2*avg (u^(i+j+1)) := by
  have a : U*U=(2:ℝ) • u := by
    apply wave_ext
    intro t
    change atPhase U t*atPhase U t=2*atPhase u t
    rw [←sq,U_sq]
  rw [pair,mul_mul_mul_comm,a,smul_mul_assoc,←pow_add,←pow_succ',map_smul,smul_eq_mul]

theorem pair_Uv (i j : ℕ) :
    pair (U*u^i) (vW*r*u^j)=
      -(avg (u^(i+j+2))-γ*avg (u^(i+j+1)))/(↑(i+j:ℕ)+1:ℝ) := by
  rw [pair,mul_mul_mul_comm,←pow_add,←mul_assoc U vW,mul_comm (U*vW),show U*vW=G from rfl,rG]

theorem pair_rr0 : pair r (r*u^0)=h := by rw [pair,pow_zero,mul_one,←sq,h]
theorem pair_rr1 : pair r (r*u^1)=γ*h := by rw [pair,pow_one,←mul_assoc,←sq,r_sq_u]
theorem pair_rr2 : pair r (r*u^2)=(h+2*(γ/5-γ^3))/3 := by
  have v := rG 0
  have a := rG 1
  norm_num [mean_u,second,third] at v a
  rw [pair,←mul_assoc,←sq,r_sq_u_sq,a,v]
  ring

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.pair_UU
#print axioms ClosedSimilarity.Limits.Selected.pair_Uv
#print axioms ClosedSimilarity.Limits.Selected.pair_rr2

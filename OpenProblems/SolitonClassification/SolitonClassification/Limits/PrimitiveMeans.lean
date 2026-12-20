import SolitonClassification.Limits.ExactLevels

/-! # Mixed moments follow from three integrations by parts -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem rG (j : ℕ) : avg (r*G*u^j)=
    -(avg (u^(j+2))-γ*avg (u^(j+1)))/(j+1:ℝ) := by
  have e := r_d.parts (u_d.power (j+1))
  rw [Nat.succ_sub_one,mul_smul_comm,map_smul,smul_eq_mul,sub_mul,smul_mul_assoc,one_mul,
    map_sub,map_smul,smul_eq_mul,show u*u^(j+1)=u^(j+2) from (pow_succ' _ _).symm,
    show r*(u^j*G)=r*G*u^j by ring] at e
  rw [eq_div_iff (by positivity)]
  push_cast at e
  linarith only [e]

theorem r_sq_u : avg (r^2*u)=γ*h := by
  have e := (r_d.power 3).mean
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,map_smul,mul_sub,mul_smul_comm,
    mul_one,map_sub,smul_eq_mul] at e
  change _=γ*avg (r^2)
  linarith only [e]

theorem r_sq_u_sq : avg (r^2*u^2)=(h+2*(avg (r*G*u)-γ*avg (r*G)))/3 := by
  have e := (r_d.power 2).parts G_d
  have v : r*(u-γ • (1:Wave))*G=r*G*u-γ • (r*G) := by
    rw [mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc];ring
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_sub (r^2),
    smul_mul_assoc,mul_smul_comm,mul_one,v,map_sub,map_smul,smul_eq_mul] at e
  unfold h
  linarith only [e]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.rG
#print axioms ClosedSimilarity.Limits.Selected.r_sq_u
#print axioms ClosedSimilarity.Limits.Selected.r_sq_u_sq

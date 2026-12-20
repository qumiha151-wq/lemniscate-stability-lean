import SolitonClassification.Limits.MeanZeroInverse

/-! # A symmetric bilinear phase average and its mixed moments -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def pair (f g : Wave) := avg (f*g)
theorem pair_comm (f g : Wave) : pair f g=pair g f := by rw [pair,pair,mul_comm]

theorem pair_add (f g k : Wave) : pair f (g+k)=pair f g+pair f k :=
  by rw [pair,pair,pair,mul_add,map_add]

theorem pair_sub (f g k : Wave) : pair f (g-k)=pair f g-pair f k :=
  by rw [pair,pair,pair,mul_sub,map_sub]

theorem pair_scale (f g : Wave) (t : ℝ) : pair f (t • g)=t*pair f g :=
  by rw [pair,pair,mul_smul_comm,map_smul,smul_eq_mul]

theorem pair_odd {f g : Wave} (a : reflect f=f) (b : reflect g= -g) : pair f g=0 := by
  apply odd_zero
  rw [reflected_mul,a,b,mul_neg]

theorem pair_rG (j : ℕ) : pair r (G*u^j)=
    -(avg (u^(j+2))-γ*avg (u^(j+1)))/(j+1:ℝ) := by
  rw [pair,←mul_assoc,rG]

theorem pair_Gr (j : ℕ) : pair G (r*u^j)=
    -(avg (u^(j+2))-γ*avg (u^(j+1)))/(j+1:ℝ) := by
  rw [pair,←mul_assoc,mul_comm G,rG]

theorem pair_GG (j : ℕ) : pair G (G*u^j)=2*(avg (u^(j+1))-avg (u^(j+3))) := by
  have a : G*G=(2:ℝ) • (u-u^3) := by
    apply wave_ext
    intro t
    change atPhase G t*atPhase G t=2*(atPhase u t-atPhase u t^3)
    rw [←sq,G_sq];ring
  rw [pair,←mul_assoc,a,smul_mul_assoc,sub_mul,←pow_add,Nat.add_comm 3 j,pow_succ' u j,
    map_smul,map_sub,smul_eq_mul]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.pair_rG
#print axioms ClosedSimilarity.Limits.Selected.pair_Gr
#print axioms ClosedSimilarity.Limits.Selected.pair_GG

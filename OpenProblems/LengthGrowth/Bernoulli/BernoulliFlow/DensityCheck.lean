import BernoulliFlow.LocalDensity

/-! # Identification of the integer forms with the differential expression -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace BernoulliFlow


namespace Contraction

namespace Bound

set_option maxHeartbeats 36000000
set_option maxRecDepth 24000

theorem coefficients (u w v y h z q e : ℝ) (hw : w^2=1-u^4) :
    Gram.eval (point u w v y h z q e) Gram.table=
      10240000000000000000*expression u w (1.65*v) y h z q e := by
  simp only [Gram.table,Gram.eval,Gram.val,point,expression,primitiveTest,rest,divergence,
    shift,cur,vel,fA,dA,fB,dB,fC,dC,fD,dD,fE,dE,fF,dF,fG,dG,fH,dH,fI,dI,fJ,dJ,fK,dK,fL,dL,fM,dM,fN,dN,r]
  ring_nf
  simp only [hw]
  ring

theorem local_bound (u w y h z g e : ℝ) (hw : w^2=1-u^4) (b : |h|≤1.65) :
    0.03*h^2+0.94556*(h^2-3.8*e^2)+2.68545*primitiveTest u w h z e+
      divergence u w h y h z g e ≤ (g+shift u h h z)^2+rest u h h z := by
  have a : |h/1.65| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<1.65),div_le_iff₀ (by norm_num : (0:ℝ)<1.65)]
    linarith only [b]
  have p := Gram.nonneg (point u w (h/1.65) y h z (g+shift u h h z) e) a
  rw [coefficients _ _ _ _ _ _ _ _ hw,show 1.65*(h/1.65)=h by ring,
    expression,add_sub_cancel_right] at p
  linarith only [p]

end Bound

end Contraction

end BernoulliFlow

#print axioms BernoulliFlow.Contraction.Bound.coefficients
#print axioms BernoulliFlow.Contraction.Bound.local_bound

import SolitonClassification.Cycles.EndpointLinear

/-! # Uniform first order remainder for two states at a common parameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strict_error [ProperSpace E] {F : P × E → Family.Data E} {a : P} {z : E}
    (s : ContDiffAt ℝ ∞ F (a,z)) {η : ℝ} (i : 0<η) :
    ∀ᶠ v in 𝓝 ((⊤:Index),(a,z),(a,z)), v.2.1.1=v.2.2.1 →
      ‖F v.2.1 v.1-F v.2.2 v.1-linearPart F (a,z) ⊤ (v.2.1.2-v.2.2.2)‖≤
        η*‖v.2.1.2-v.2.2.2‖ := by
  have e : 0<η/2 := by positivity
  have r := (s.hasStrictFDerivAt (by simp)).isLittleO.bound e
  rw [nhds_prod_eq]
  filter_upwards [(motion_limit F (a,z) e).prod_mk r] with ⟨n,⟨p,x⟩,⟨q,y⟩⟩ u l
  change p=q at l
  subst q
  have w : ‖F (p,x)-F (p,y)-fderiv ℝ F (a,z) ((p,x)-(p,y))‖≤
      η/2*‖(p,x)-(p,y)‖ := u.2
  rw [show (p,x)-(p,y)=(0,x-y) by simp [Prod.mk_sub_mk],Prod.norm_def,norm_zero,
    max_eq_right (norm_nonneg _)] at w
  have k := ((F (p,x)-F (p,y)-fderiv ℝ F (a,z) (0,x-y)).norm_coe_le_norm n).trans w
  have m : ‖linearPart F (a,z) n (x-y)-linearPart F (a,z) ⊤ (x-y)‖≤η/2*‖x-y‖ :=
    ((linearPart F (a,z) n-linearPart F (a,z) ⊤).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right u.1 (norm_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub (F (p,x) n-F (p,y) n)
    (linearPart F (a,z) n (x-y)) (linearPart F (a,z) ⊤ (x-y))).trans
      ((add_le_add k m).trans (by dsimp;linarith))

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.strict_error

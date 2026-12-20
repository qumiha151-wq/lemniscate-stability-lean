import SolitonClassification.Mirror.PositiveMark

/-! # The clock of each positive mark lies on the zero phase section -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

namespace Origin
variable {p : Profile} {x : ℝ} (o : Origin p x)
include o

theorem phase_section (g : p.slow.Chart) : p.SectionAt (g.time.symm x) := by
  let d := g.time.symm x
  have u := g.position d
  have v := g.velocity d
  rw [show g.time d=x from g.time.apply_symm_apply _,o.maximum] at u
  rw [show g.time d=x from g.time.apply_symm_apply _,o.vertical] at v
  have a := read_spin (u.symm.trans crest_data.1.symm) (v.symm.trans crest_data.2.symm)
  have b : spin (BernoulliGeometry.angle (p.slow.phaseAt d)-
      BernoulliGeometry.angle Limits.crest)=1 := by
    apply mul_right_cancel₀ (show spin (BernoulliGeometry.angle Limits.crest)≠0
      from Complex.exp_ne_zero _)
    rw [spin_sub,a,one_mul]
  obtain ⟨m,y⟩ := spin_integral.mp b
  have e := integer_drift (L:=cycle) (g:=BernoulliGeometry.angle)
    (β:=2*π) Minimum.clock_step m Limits.crest
  have w := angle_order.injective ((sub_eq_iff_eq_add'.mp y).trans e.symm)
  rw [Motion.phaseAt,add_comm] at w
  have k := add_left_cancel w
  intro f t
  rw [mul_add,k, (at_p f).int_mul m]

end Origin

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Origin.phase_section

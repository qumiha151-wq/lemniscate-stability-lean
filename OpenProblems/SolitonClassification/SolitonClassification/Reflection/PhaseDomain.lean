import SolitonClassification.Reflection.PhaseScale

/-! # Positive phase speed as an open condition in the space of waves -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

open Family.Pointwise

def denom (v : Input) : Wave :=
  constant v.2.2.1.1+v.1.2 • fast v.2.1.1 v.2.1.2

def region : Set Input :=
  {v | 0<v.2.2.1.1 ∧ denom v∈domain (AddCircle cycle) (Ioi 0)}

def clock (v : Input) : Wave :=
  v.1.1 • post (fun x : ℝ => x⁻¹) (denom v)

theorem denom_cd : ContDiff ℝ ∞ denom := by
  unfold denom fast L
  fun_prop

theorem region_open : IsOpen region :=
  (isOpen_lt continuous_const continuous_snd.snd.fst.fst).inter
    ((domain_open isOpen_Ioi).preimage denom_cd.continuous)

theorem region_zero (H : ℝ) {z : State} (p : 0<z.2.1.1) :
    ((H,0),z)∈region := by
  refine ⟨p,?_⟩
  rintro _ ⟨t,rfl⟩
  simpa only [denom,zero_smul,add_zero,constant_apply,mem_Ioi] using! p

theorem recip_cd : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹) (Ioi 0) :=
  contDiffOn_id.inv fun _ h => ne_of_gt h

theorem clock_cd : ContDiffOn ℝ ∞ clock region := by
  apply contDiffOn_fst.fst.smul
  exact (smooth isOpen_Ioi recip_cd).comp denom_cd.contDiffOn (fun _ h => h.2)

theorem clock_at {v : Input} (p : v∈region) (θ : ℝ) :
    atPhase (clock v) θ=v.1.1/atPhase (denom v) θ := by
  rw [clock,at_scale,div_eq_mul_inv]
  exact congrArg (v.1.1*·) (post_apply recip_cd.continuousOn p.2 _)

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.region_open
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.clock_cd
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.clock_at

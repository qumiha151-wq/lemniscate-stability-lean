import LengthGrowth.TwoEnds.FiniteTraces

/-! # The H4 half-line domain without parity and its finite boundary quotient -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

def freeDomain : Submodule ℂ Jet where
  carrier := {d | Compatible d}
  zero_mem' := (domain.zero_mem : (0 : Jet) ∈ domain).1
  add_mem' := fun u v => compat_add u v
  smul_mem' c _ h := compat_mul h c

abbrev Free := ↥freeDomain

theorem free_closed : IsClosed (freeDomain : Set Jet) := by
  have e : (freeDomain : Set Jet) =
      ⋂ i : Fin 4, {x : Jet | rep (x i.castSucc) (x i.succ) =ᵐ[half] ⇑(x i.castSucc)} := by
    ext x
    rw [mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun i => spatial_closed.preimage (f := fun x : Jet => (x i.castSucc,x i.succ))
    (by fun_prop)

instance : CompleteSpace Free := @IsClosed.completeSpace_coe _ _ _ _ free_closed

def freeTrace (i : Fin 4) : Free →L[ℂ] ℂ where
  toFun d := boundary d.val i
  map_add' _ _ := tag_add _ _ i
  map_smul' c _ := tag_mul _ c i
  cont := (rep_cont 0 le_rfl).comp
    ((readJet freeDomain i.castSucc).continuous.prodMk (readJet freeDomain i.succ).continuous)

def tests : Free →L[ℂ] (ℂ × ℂ) := (freeTrace 0).prod (freeTrace 2)

def forgetTrace : (LinearMap.ker tests.toLinearMap) →L[ℂ] D :=
  (freeDomain.subtypeL.comp (LinearMap.ker tests.toLinearMap).subtypeL).codRestrict domain
    fun d => ⟨d.val.property,congrArg Prod.fst (show tests d.val = 0 from d.property),
      congrArg Prod.snd (show tests d.val = 0 from d.property)⟩

namespace ArmModel
variable (M : ArmModel a)

def perturb : Free →L[ℂ] H := M.T.comp (lowJet.comp freeDomain.subtypeL)
def onArm : Free →L[ℂ] H := M.op.comp freeDomain.subtypeL

theorem free_compact (j : Realization a J) : IsCompactOperator M.perturb := by
  apply compact_from_kernel tests
  have e : M.perturb.comp (LinearMap.ker tests.toLinearMap).subtypeL = J.comp forgetTrace :=
    ContinuousLinearMap.ext fun d => M.odd_eq j (forgetTrace d)
  rw [e]
  exact j.compact.comp_clm _

end ArmModel

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.free_closed
#print axioms LengthGrowth.TwoEnds.ArmModel.free_compact

import LengthGrowth.ActualFlow.RadialSlabJetTrace
import LengthGrowth.ActualFlow.ForwardDissipation

noncomputable section
open Set
open scoped ContDiff
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

theorem geometry_from_tangent_derivative {γ η:ℝ→ℂ} (same:deriv γ=deriv η) :
    speed γ=speed η ∧ normal γ=normal η ∧ force γ=force η := by
  have sp:speed γ=speed η:=by funext x;rw [speed,speed,same]
  have tan:tangent γ=tangent η:=by funext x;rw [tangent,tangent,arcDerivative,arcDerivative,sp,same]
  have nor:normal γ=normal η:=by funext x;rw [normal,normal,tan]
  have cur:curvature γ=curvature η:=by funext x;rw [curvature,curvature,tan,sp]
  have grad:curvatureGradient γ=curvatureGradient η:=by funext x;rw [curvatureGradient,curvatureGradient,arcDerivative,arcDerivative,cur,sp]
  exact ⟨sp,nor,funext (fun x=>by rw [force,force,curvatureSecond,curvatureSecond,arcDerivative,arcDerivative,grad,sp,cur])⟩

def moveCenter (D:ForwardImmersion) (O:ℂ):ForwardImmersion where
  period:=D.period
  period_pos:=D.period_pos
  position:=fun t u=>D.position t u-O
  periodic:=fun t ht u=>congrArg (fun z=>z-O) (D.periodic t ht u)
  initial_smooth:=D.initial_smooth.sub contDiff_const
  interior_joint_smooth:=D.interior_joint_smooth.sub contDiffOn_const
  immersion:=fun t ht u=>by rw [deriv_sub_const];exact D.immersion t ht u
  spatial_jets_continuous:=by
    intro j hj
    have x:=regularJets.of_iterated D.position j (fun k hk=>D.spatial_jets_continuous k (hk.trans hj))
    have cf:ContDiff ℝ ∞ (fun z:ℂ=>z-O):=contDiff_id.sub contDiff_const
    exact regularJets.top _ j (regularJets.outer isOpen_univ _ cf.contDiffOn j D.position
      (fun _ ht=>D.position_slice_smooth ht) x (fun _ _ _=>mem_univ _))

theorem moveCenter_normal {D:ForwardImmersion} (O:ℂ) (flow:D.IsNormalFEF) : (moveCenter D O).IsNormalFEF := by
  intro t ht u
  have geo:=geometry_from_tangent_derivative (η:=D.position t) (deriv_sub_const_fun (f:=D.position t) O)
  change HasDerivAt (fun x=>D.position x u-O) (-(force (fun v=>D.position t v-O) u:ℂ) * normal (fun v=>D.position t v-O) u) t
  rw [geo.2.1,geo.2.2]
  exact (flow t ht u).sub_const O

theorem moveCenter_length (D:ForwardImmersion) (O:ℂ) (t:ℝ) :
    materialLength ((moveCenter D O).position t) (moveCenter D O).period=
      materialLength (D.position t) D.period := by
  have geo:=geometry_from_tangent_derivative (η:=D.position t) (deriv_sub_const_fun (f:=D.position t) O)
  change materialLength (fun v=>D.position t v-O) D.period=_
  rw [materialLength,geo.1]
  rfl

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.moveCenter_normal

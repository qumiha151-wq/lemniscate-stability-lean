import LengthGrowth.ActualFlow.RadialSlabJetTrace
import LengthGrowth.ActualFlow.RadialPhysicalChartEquation

noncomputable section
open Set
open scoped ContDiff
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

structure FixedLabel (D:ForwardImmersion) where
  q:ℝ→ℝ
  period:ℝ
  period_pos:0<period
  smooth:ContDiff ℝ ∞ q
  positive:∀u,0<deriv q u
  shift:∀u,q (u+period)=q u+D.period

namespace FixedLabel
variable {D:ForwardImmersion} (Q:FixedLabel D)

def labelMap:Material.LabelMap D.interior where
  period:=Q.period
  period_pos:=Q.period_pos
  q:=fun _=>Q.q
  smooth:=(Q.smooth.comp contDiff_snd).contDiffOn
  degreeOne:=fun _ _=>Q.shift
  positive:=fun _ _=>Q.positive

def pullback:ForwardImmersion where
  period:=Q.period
  period_pos:=Q.period_pos
  position:=fun t=>D.position t ∘ Q.q
  periodic:=fun t ht u=>by
    change D.position t (Q.q (u+Q.period))=D.position t (Q.q u)
    rw [Q.shift,D.periodic t ht]
  initial_smooth:=D.initial_smooth.comp Q.smooth
  interior_joint_smooth:=Q.labelMap.reparam.joint_smooth
  immersion:=by
    intro t ht u
    rw [(((D.position_slice_smooth ht).differentiable (by simp) (Q.q u)).hasDerivAt.scomp u
      (Q.smooth.differentiable (by simp) u).hasDerivAt).deriv]
    exact smul_ne_zero (Q.positive u).ne' (D.immersion t ht _)
  spatial_jets_continuous:=by
    intro j hj
    let I:=Ici (0:ℝ)
    have sr:=regularJets.of_iterated D.position j (fun k hk=>D.spatial_jets_continuous k (hk.trans hj))
    have sq:=regularJets.of_iterated (I:=I) (fun _=>Q.q) j (fun k _=>
      (((contDiff_infty.mp Q.smooth k).continuous_iteratedDeriv k le_rfl).comp continuous_snd).continuousOn)
    exact regularJets.top _ j (regularJets.relabel D.position (fun _=>Q.q)
      (fun _ ht=>D.position_slice_smooth ht) (fun _ _=>Q.smooth) j sr sq)

theorem normal_flow (flow:D.IsNormalFEF) : Q.pullback.IsNormalFEF := by
  intro t ht u
  have f:=congrFun (Q.labelMap.force_eq ht) u
  have v:=congrFun (Q.labelMap.tangent_eq ht) u
  change force (Q.pullback.position t) u=force (D.position t) (Q.q u) at f
  change tangent (Q.pullback.position t) u=tangent (D.position t) (Q.q u) at v
  change HasDerivAt (fun x=>D.position x (Q.q u)) (-(force (Q.pullback.position t) u:ℂ) *
    (Complex.I*tangent (Q.pullback.position t) u)) t
  rw [f,v]
  exact flow t ht _

theorem length_eq {t:ℝ} (ht:0<t) :
    materialLength (Q.pullback.position t) Q.pullback.period=materialLength (D.position t) D.period :=
  Q.labelMap.length_eq ht

end FixedLabel
end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.FixedLabel.normal_flow

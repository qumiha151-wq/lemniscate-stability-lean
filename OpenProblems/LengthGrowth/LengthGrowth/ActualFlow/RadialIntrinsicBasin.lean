import LengthGrowth.ActualFlow.RadialRawSharp
import LengthGrowth.ActualFlow.RadialStaticLabel
import LengthGrowth.ActualFlow.RadialChangeCenter

noncomputable section
open Set Filter
open scoped ContDiff Topology
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

/-- The supplied relabeling is only a parametrization of the initial curve.
The original material labels and original center are used in the conclusion. -/
theorem sharp_length_from_initial_parametrization {D:ForwardImmersion} (flow:D.IsNormalFEF)
    (O:ℂ) (Q:FixedLabel D) {R m:ℝ} (hr:0<R) (hm:0<m) (per:Q.period=period*m)
    (h:ℝ→ℝ) (sh:ContDiff ℝ ∞ h) (ph:Function.Periodic h period)
    (initial:∀u,D.position 0 (Q.q u)=O+materialPolarPosition R (fun y=>1+h (y/m)) id u)
    (small:moment m 1 (complexify h)<basinRadius) :
    Tendsto (fun t=>materialLength (D.position t) D.period^4/t) atTop (𝓝 (2*(period*m)^4)) := by
  let E:=moveCenter Q.pullback O
  have input:InitialPolar E R m h := by
    refine ⟨hr,hm,per,sh,ph,funext (fun u=>?_),small⟩
    change D.position 0 (Q.q u)-O=_
    rw [initial];abel
  have lim:=input.sharp_length (moveCenter_normal O (Q.normal_flow flow))
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [moveCenter_length,Q.length_eq ht]

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.sharp_length_from_initial_parametrization

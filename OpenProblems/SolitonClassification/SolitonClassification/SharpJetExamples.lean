import SolitonClassification.JetSupportMeasurements
import SolitonClassification.PhysicalGlobalExistence

noncomputable section
namespace ClosedSimilarity.JetSampling

private theorem nonconstant_at_unit_speed {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    (hv : u.v 0=1) : ∃s t,u.k s≠u.k t := by
  by_contra! same
  have flat : u.k=fun _=>u.k 0 := funext fun s=>same s 0
  have dz : HasDerivAt u.k 0 0 := by rw [flat]; exact hasDerivAt_const _ _
  linarith only [(u.dk 0).unique dz,hv]

/-- Two different similarity generators give genuine whole-line supports
with the same signed curvature seven-jet and different eighth derivatives. -/
theorem seven_jet_fails_on_real_profiles :
    ∃(u : PeriodicSupportProfile 25 0 0) (v : PeriodicSupportProfile 24 1 0),
      (∃s t,u.k s≠u.k t) ∧ (∃s t,v.k s≠v.k t) ∧
      (∀j≤7,iteratedDeriv j u.k 0=iteratedDeriv j v.k 0) ∧
      iteratedDeriv 8 u.k 0= -7730 ∧ iteratedDeriv 8 v.k 0= -7830 := by
  obtain ⟨u,hu⟩:=PhysicalFlow.realizes 25 0 ![1,1,-1/10,3/10]
  obtain ⟨v,hv⟩:=PhysicalFlow.realizes 24 1 ![1,1,-137/1154,403/1154]
  have u1 : u.v 0=1 := congrFun hu 1
  have v1 : v.v 0=1 := congrFun hv 1
  obtain ⟨u0,ud1,u2,u3,u4,u5,u6,u7,u8⟩:=
    sharp_sample_0 u 0 (congrFun hu 0) u1 (congrFun hu 2) (congrFun hu 3)
  obtain ⟨v0,vd1,v2,v3,v4,v5,v6,v7,v8⟩:=
    sharp_sample_1 v 0 (congrFun hv 0) v1 (congrFun hv 2) (congrFun hv 3)
  refine ⟨u,v,nonconstant_at_unit_speed u u1,nonconstant_at_unit_speed v v1,?_,u8,v8⟩
  intro j hj
  change sample u 0 j=sample v 0 j
  interval_cases j <;> linarith

#print axioms seven_jet_fails_on_real_profiles
end ClosedSimilarity.JetSampling

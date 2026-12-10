import LengthGrowth.ActualFlow.RadialBoundaryComposition
import LengthGrowth.ActualFlow.RadialSlabAtlas
import LengthGrowth.ActualFlow.RadialAngleJetIdentity

noncomputable section
open Set
open scoped ContDiff ComplexConjugate
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

theorem regularJets.of_iterated {I:Set ℝ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f:ℝ→ℝ→E) (j:ℕ) (all:∀k≤j,ContinuousOn (fun z:ℝ×ℝ=>iteratedDeriv k (f z.1) z.2) (cylinder I)) :
    regularJets I j f := by
  induction j generalizing f with
  | zero=>
    apply (all 0 (by decide)).congr
    rintro ⟨t,u⟩ _;simp
  | succ j ih=>
    refine ⟨?_,ih (spaceD f) ?_⟩
    · apply (all 0 (Nat.zero_le _)).congr
      rintro ⟨t,u⟩ _;simp
    intro k hk
    simpa only [iteratedDeriv_succ',spaceD] using all (k+1) (Nat.succ_le_succ hk)

theorem regularJets.top {I:Set ℝ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f:ℝ→ℝ→E) (j:ℕ) (h:regularJets I j f) :
    ContinuousOn (fun z:ℝ×ℝ=>iteratedDeriv j (f z.1) z.2) (cylinder I) := by
  induction j generalizing f with
  | zero=>
    apply h.continuous.congr
    rintro ⟨t,u⟩ _;simp
  | succ j ih=>simpa only [iteratedDeriv_succ',spaceD] using ih (spaceD f) h.2

theorem closed_radial_trace (D:ForwardImmersion) {T A:ℝ} {φ:ℝ→ℝ} (C:ClosedPolarSlab D T A φ)
    (nz:∀t∈Icc 0 T,∀u,D.position t u≠0) :
    regularJets (Icc 0 T) 3 C.interior.radius := by
  let K:=Icc 0 T
  let X:=D.position
  let θ:=C.interior.angle
  let g:=C.interior.inverse
  have sf t (ht:t∈K) := D.position_slice_smooth ht.1
  have xf : regularJets K 3 X := regularJets.of_iterated X 3
    (fun j hj=>(D.spatial_jets_continuous j (by omega)).mono (fun _ hz=>⟨hz.1.1,hz.2⟩))
  let Q:=fun (v:ℂ × ℂ)=>radialCross v.1 v.2/‖v.1‖^2
  let good: Set (ℂ × ℂ):={v|v.1≠0}
  have op:IsOpen good:=isOpen_ne_fun continuous_fst continuous_const
  have sq:ContDiffOn ℝ ∞ Q good := by
    unfold Q radialCross
    apply ContDiffOn.div
    · exact Complex.imCLM.contDiff.comp_contDiffOn (((Complex.conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd).contDiffOn)
    · exact (contDiffOn_fst.norm_sq ℝ)
    · exact fun z h=>pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have v t (ht:t∈K):ContDiff ℝ ∞ (spaceD X t):=(contDiff_infty_iff_deriv.mp (sf t ht)).2
  have B:=regularJets.pair sf v 2 xf.lower xf.2
  have jQ:=regularJets.outer op Q sq 2 (fun t u=>(X t u,spaceD X t u)) (fun t ht=>(sf t ht).prodMk (v t ht)) B
    (fun t ht u=>nz t ht u)
  have dθ : regularJets K 2 (spaceD θ) := by
    apply regularJets.congr _ 2 jQ
    intro t ht
    funext u
    exact phase_derivative_quotient (nz t ht u) ((sf t ht).differentiable (by simp) u)
      ((C.slice_angle t ht).differentiable (by simp) u) (C.lift t ht)
  have jθ:regularJets K 3 θ:=⟨C.angle_continuous,dθ⟩
  have jg:=regularJets.inverse θ g C.slice_angle C.slice_inverse C.orientation C.right C.inverse_continuous 3 jθ
  have xg:=regularJets.relabel X g sf C.slice_inverse 3 xf jg
  have smoothNorm : ContDiffOn ℝ ∞ (fun z:ℂ=>‖z‖) {z:ℂ|z≠0} :=
    fun _ hx=>(contDiffAt_norm ℝ hx).contDiffWithinAt
  have rad:=regularJets.outer (isOpen_ne_fun continuous_id continuous_const) (fun z:ℂ=>‖z‖) smoothNorm 3 _ (fun t ht=>(sf t ht).comp (C.slice_inverse t ht))
    xg (fun t ht u=>nz t ht _)
  exact regularJets.congr (fun t ht=>funext (C.radial t ht)) 3 rad

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.closed_radial_trace

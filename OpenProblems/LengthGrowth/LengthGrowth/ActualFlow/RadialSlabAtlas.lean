import LengthGrowth.ActualFlow.RadialPhysicalLift
import LengthGrowth.ActualFlow.RadialBoundaryInverse
import LengthGrowth.ActualFlow.RadialForwardEndpoint

noncomputable section
open Set Filter
open scoped Topology ContDiff
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

structure OneSidedPolarAtlas (D:ForwardImmersion) (K J:Set ℝ) (A:ℝ) (φ:ℝ→ℝ) where
  interior : MaterialPolarChart J D.period A D.position
  start : interior.angle 0=φ
  angle_continuous : ContinuousOn (Function.uncurry interior.angle) (K ×ˢ (univ:Set ℝ))
  inverse_continuous : ContinuousOn (Function.uncurry interior.inverse) (K ×ˢ (univ:Set ℝ))
  slice_angle : ∀t∈K,ContDiff ℝ ∞ (interior.angle t)
  slice_inverse : ∀t∈K,ContDiff ℝ ∞ (interior.inverse t)
  orientation : ∀t∈K,∀u,0<deriv (interior.angle t) u
  left : ∀t∈K,∀u,interior.inverse t (interior.angle t u)=u
  right : ∀t∈K,∀y,interior.angle t (interior.inverse t y)=y
  radial : ∀t∈K,∀y,interior.radius t y=‖D.position t (interior.inverse t y)‖
  lift : ∀t∈K,∀u,D.position t u=(‖D.position t u‖:ℂ)*axis (interior.angle t u)
  drift : ∀t∈K,∀u,interior.angle t (u+D.period)=interior.angle t u+A

abbrev ClosedPolarSlab (D:ForwardImmersion) (T A:ℝ) := OneSidedPolarAtlas D (Icc 0 T) (Ioo 0 T) A

private theorem smooth_slice_inverse (θ g:ℝ→ℝ) (st:ContDiff ℝ ∞ θ) (pos:∀u,0<deriv θ u)
    (l:∀u,g (θ u)=u) (r:∀y,θ (g y)=y) : ContDiff ℝ ∞ g := by
  have sθ : ContDiffOn ℝ ∞ (Function.uncurry (fun (_:ℝ)=>θ)) ((univ:Set ℝ) ×ˢ univ) :=
    (st.comp contDiff_snd).contDiffOn
  have sg := joint_smooth_phase_inverse (g:=fun (_:ℝ)=>g) isOpen_univ sθ (fun _ _ u=>(pos u).ne')
    (fun _ _=>l) (fun _ _=>r)
  exact joint_smooth_space_slice (f:=fun (_:ℝ)=>g) sg (mem_univ (0:ℝ))

/-- A positive-radius, positively transverse material slab admits a single
polar coordinate agreeing exactly with the original angular labeling. -/
theorem material_atlas_of_retraction (D:ForwardImmersion) {K J:Set ℝ} (jo:IsOpen J) (sub:J⊆K) (jpos:J⊆Ioi 0)
    (knn:K⊆Ici 0) (zero:(0:ℝ)∈K) (τ:ℝ→ℝ) (cτ:Continuous τ) (τmem:∀t,τ t∈K) (τeq:∀t∈K,τ t=t) {A:ℝ} (ha:0<A)
    (φ:ℝ→ℝ) (sφ:ContDiff ℝ ∞ φ)
    (initial:∀u,D.position 0 u=(‖D.position 0 u‖:ℂ)*axis (φ u))
    (shift:∀u,φ (u+D.period)=φ u+A)
    (good:∀t∈K,∀u,0<‖D.position t u‖ ∧ 0<radialCross (D.position t u) (deriv (D.position t) u)) :
    Nonempty (OneSidedPolarAtlas D K J A φ) := by
  let Ω:=J ×ˢ (univ:Set ℝ)
  have Ωo:IsOpen Ω:=jo.prod isOpen_univ
  let f:=fun z:ℝ×ℝ=>(τ z.1,z.2)
  have cf:Continuous f:=(cτ.comp continuous_fst).prodMk continuous_snd
  let X:=fun z:ℝ×ℝ=>D.position (τ z.1) z.2
  have dc : ContinuousOn (fun z:ℝ×ℝ=>D.position z.1 z.2) (Ici 0 ×ˢ (univ:Set ℝ)) := by
    simpa only [iteratedDeriv_zero] using D.spatial_jets_continuous 0 (by decide)
  have cx:Continuous X:=dc.comp_continuous (f:=f) cf (fun z=>⟨(knn (τmem _)),mem_univ _⟩)
  have same (t) (h:t∈K) u : X (t,u)=D.position t u:=by simp only [X,τeq t h]

  obtain ⟨F,at0,repr,drift⟩:=physical_global_lift X cx (fun z=>norm_pos_iff.mp (good _ (τmem _) z.2).1)
    (fun t u=>D.periodic _ (knn (τmem t)) u) φ sφ.continuous (fun u=>by simpa only [same 0 zero] using initial u) shift
  let θ:=fun t u=>F (t,u)
  have cθ:Continuous (Function.uncurry θ):=F.continuous
  have realX t (hw:t∈K) u : D.position t u=(‖D.position t u‖:ℂ)*axis (θ t u) := by
    simpa only [same t hw] using repr (t,u)
  have sq t (hw:t∈K) : ContDiff ℝ ∞ (θ t) := by
    apply contDiff_iff_contDiffAt.mpr
    intro u
    exact smooth_of_continuous_angular_lift (D.position_slice_smooth (knn hw)).contDiffAt
      ((F.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)
      (norm_pos_iff.mp (good t hw u).1) (.of_forall (realX t hw))
  have sx : ContDiffOn ℝ ∞ (Function.uncurry θ) Ω := by
    intro z hz
    have x := D.interior_joint_smooth.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show z∈Ioi 0 ×ˢ (univ:Set ℝ) from ⟨jpos hz.1,mem_univ _⟩))
    apply ContDiffAt.contDiffWithinAt
    apply smooth_of_continuous_angular_lift x F.continuous.continuousAt (norm_pos_iff.mp (good _ (sub hz.1) _).1)
    filter_upwards [Ωo.mem_nhds hz] with w hw
    exact realX w.1 (sub hw.1) w.2
  have ori t (hw:t∈K) u : 0<deriv (θ t) u := phase_derivative_sign (norm_pos_iff.mp (good t hw u).1)
    ((D.position_slice_smooth (knn hw)).differentiable (by simp) u) ((sq t hw).differentiable (by simp) u)
    (realX t hw) (good t hw u).2
  let g := fun t=>Function.invFun (θ t)
  have inc t (hw:t∈K) := strictMono_of_deriv_pos (ori t hw)
  have l t (hw:t∈K) : Function.LeftInverse (g t) (θ t) := Function.leftInverse_invFun (inc t hw).injective
  have r t (hw:t∈K) : Function.RightInverse (g t) (θ t) := Function.rightInverse_invFun
    (surjective_of_phase_drift (sq t hw).continuous D.period_pos ha (drift t))
  have sg:=joint_smooth_phase_inverse jo sx (fun t z u=>(ori t (sub z) u).ne') (fun t z=>l t (sub z))
    (fun t z=>r t (sub z))
  have cg:=inverse_continuous_on_time (J:=K) (θ:=θ) (g:=g)
    (fun u=>(F.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn) inc r
  let rad:=fun t y=>‖D.position t (g t y)‖
  have sr : ContDiffOn ℝ ∞ (Function.uncurry rad) Ω := by
    have inΩ (z:ℝ×ℝ) (hz:z∈Ω) : (z.1,g z.1 z.2)∈Ioi 0 ×ˢ (univ:Set ℝ) := ⟨jpos hz.1,mem_univ _⟩
    exact (D.interior_joint_smooth.comp (contDiffOn_fst.prodMk sg) inΩ).norm ℝ (fun z hz=>norm_pos_iff.mp (good _ (sub hz.1) _).1)
  have gd t (hw:t∈K) y : g t (y+A)=g t y+D.period := by
    apply (inc t hw).injective
    rw [r t hw (y+A),show θ t (g t y+D.period)=θ t (g t y)+A from drift t (g t y),r t hw y]
  let atlas : MaterialPolarChart J D.period A D.position :=
    ⟨θ,g,rad,sx,sg,sr,(fun t z=>ori t (sub z)),(fun t _=>drift t),(fun t z=>gd t (sub z)),
      (fun t z y=>by change ‖D.position t (g t (y+A))‖=_;rw [gd t (sub z),D.periodic _ (knn (sub z))]),
      (fun t z y=>(good t (sub z) (g t y)).1), (fun t z=>l t (sub z)),(fun t z=>r t (sub z)),
      (fun t z y=>by simpa only [r t (sub z) y,rad] using realX t (sub z) (g t y))⟩
  exact ⟨⟨atlas,funext at0,cθ.continuousOn,cg,sq,(fun t z=>smooth_slice_inverse (θ t) (g t) (sq t z)
    (ori t z) (l t z) (r t z)),ori,l,r,(fun _ _ _=>rfl),realX,fun t _=>drift t⟩⟩

theorem material_slab_atlas (D:ForwardImmersion) {T A:ℝ} (ht:0≤T) (ha:0<A)
    (φ:ℝ→ℝ) (sφ:ContDiff ℝ ∞ φ)
    (initial:∀u,D.position 0 u=(‖D.position 0 u‖:ℂ)*axis (φ u))
    (shift:∀u,φ (u+D.period)=φ u+A)
    (good:∀t∈Icc 0 T,∀u,0<‖D.position t u‖ ∧ 0<radialCross (D.position t u) (deriv (D.position t) u)) :
    Nonempty (ClosedPolarSlab D T A φ) := by
  exact material_atlas_of_retraction (K:=Icc 0 T) (J:=Ioo 0 T) D isOpen_Ioo (fun _ h=>⟨h.1.le,h.2.le⟩) (fun _ h=>h.1)
    (fun _ h=>h.1) ⟨le_rfl,ht⟩ (fun t=>min T (max t 0)) (continuous_const.min (continuous_id.max continuous_const))
    (fun _=>⟨le_min ht (le_max_right ..),min_le_left ..⟩) (fun _ e=>by simp [max_eq_left e.1,min_eq_right e.2]) ha φ sφ initial shift good

theorem material_halfline_atlas (D:ForwardImmersion) {A:ℝ} (ha:0<A) (φ:ℝ→ℝ) (sφ:ContDiff ℝ ∞ φ)
    (initial:∀u,D.position 0 u=(‖D.position 0 u‖:ℂ)*axis (φ u)) (shift:∀u,φ (u+D.period)=φ u+A)
    (good:∀t∈Ici 0,∀u,0<‖D.position t u‖ ∧ 0<radialCross (D.position t u) (deriv (D.position t) u)) :
    Nonempty (OneSidedPolarAtlas D (Ici 0) (Ioi 0) A φ) :=
  material_atlas_of_retraction (K:=Ici 0) (J:=Ioi 0) D isOpen_Ioi (fun _ ht=>mem_Ici.mpr (mem_Ioi.mp ht).le) (fun _ h=>h) (fun _ h=>h) (show (0:ℝ) ≤ 0 from le_rfl)
    (fun t=>max t 0) (continuous_id.max continuous_const) (fun t=>le_max_right t (0:ℝ))
    (fun _ ht=>max_eq_left ht) ha φ sφ initial shift good

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.material_slab_atlas

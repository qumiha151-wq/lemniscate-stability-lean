import LengthGrowth.ActualFlow.RadialEndpointWindow

noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

/-- The polar parameter increases by A along one period P of the material
label. Both it and its spatial inverse vary smoothly with physical time. -/
structure MaterialPolarChart (J : Set ℝ) (P A : ℝ) (X : ℝ → ℝ → ℂ) where
  angle : ℝ → ℝ → ℝ
  inverse : ℝ → ℝ → ℝ
  radius : ℝ → ℝ → ℝ
  smooth_angle : ContDiffOn ℝ ∞ (Function.uncurry angle) (J ×ˢ (univ:Set ℝ))
  smooth_inverse : ContDiffOn ℝ ∞ (Function.uncurry inverse) (J ×ˢ (univ:Set ℝ))
  smooth_radius : ContDiffOn ℝ ∞ (Function.uncurry radius) (J ×ˢ (univ:Set ℝ))
  orientation : ∀t∈J,∀u,0<deriv (angle t) u
  drift : ∀t∈J,∀u,angle t (u+P)=angle t u+A
  inverse_drift : ∀t∈J,∀y,inverse t (y+A)=inverse t y+P
  radius_periodic : ∀t∈J,Function.Periodic (radius t) A
  radius_positive : ∀t∈J,∀y,0<radius t y
  left_inverse : ∀t∈J,∀u,inverse t (angle t u)=u
  right_inverse : ∀t∈J,∀y,angle t (inverse t y)=y
  radial_position : ∀t∈J,∀y,X t (inverse t y)=(radius t y:ℂ)*axis y

theorem extend_material_polar_chart {T P A : ℝ} {J : Set ℝ} (jo : IsOpen J) (tj : T∈J)
    (hp : 0<P) (ha : 0<A) {X : ℝ → ℝ → ℂ}
    (smooth : ContDiffOn ℝ ∞ (Function.uncurry X) (J ×ˢ (univ:Set ℝ)))
    (xp : ∀ t∈J,Function.Periodic (X t) P)
    (tangent : ∀u,ContinuousAt (fun z:ℝ×ℝ=>deriv (X z.1) z.2) (T,u))
    (margin : ∀u,0<‖X T u‖ ∧ 0<radialCross (X T u) (deriv (X T) u))
    (prior : ∃ᶠ s in 𝓝[<] T, ∃φ:ℝ→ℝ,ContDiff ℝ ∞ φ ∧
      (∀u,φ (u+P)=φ u+A) ∧ ∀u,X s u=(‖X s u‖:ℂ)*axis (φ u)) :
    ∃U:Set ℝ,IsOpen U ∧ T∈U ∧ U⊆J ∧ Nonempty (MaterialPolarChart U P A X) := by
  let V := fun (t u:ℝ)=>deriv (X t) u
  have Jop:=jo.prod (isOpen_univ (X:=ℝ))
  have sat (t) (ht:t∈J) (u) : ContDiffAt ℝ ∞ (Function.uncurry X) (t,u) :=
    smooth.contDiffAt (Jop.mem_nhds ⟨ht,mem_univ _⟩)
  have vp t (ht:t∈J) : Function.Periodic (V t) P := by
    intro u
    change deriv (X t) (u+P)=deriv (X t) u
    rw [←deriv_comp_add_const (f:=X t)]
    exact congrArg (fun f:ℝ→ℂ=>deriv f u) (funext (xp t ht))
  obtain ⟨W,wo,tw,win⟩ := endpoint_window (X:=X) (V:=V) hp jo tj (fun u=>(sat T tj u).continuousAt) tangent xp vp margin
  let U:=W∩J
  have uo:IsOpen U:=wo.inter jo
  have tu:T∈U:=⟨tw,tj⟩
  have nearby : ∀ᶠ t in 𝓝[<] T,t∈U := Filter.Eventually.filter_mono nhdsWithin_le_nhds (uo.mem_nhds tu)
  obtain ⟨s,⟨φ,phi,shift,base⟩,hs⟩ := (prior.and_eventually nearby).exists
  let θ := fun t u=>updatedPhase (X t u) (X s u) (φ u)
  let Ω:=U ×ˢ (univ:Set ℝ)
  have Ωo:IsOpen Ω:=uo.prod isOpen_univ
  have sx (t) (ht:t∈U) : ContDiff ℝ ∞ (X t) := by
    apply contDiff_iff_contDiffAt.mpr
    intro u
    exact (sat t ht.2 u).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have close (t) (ht:t∈U) (u) := (win t ht.1 s hs.1 u).1
  have nz (t) (ht:t∈U) (u) : X t u≠0 := norm_pos_iff.mp (by simpa using (win t ht.1 t ht.1 u).1)
  have sθ : ContDiffOn ℝ ∞ (Function.uncurry θ) Ω := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    exact smooth_phase_update (sat z.1 hz.1.2 z.2) (((sx s hs).contDiffAt).comp z contDiffAt_snd)
      (phi.contDiffAt.comp z contDiffAt_snd) (close z.1 hz.1 z.2)
  have slice (t) (ht:t∈U) (u) : ContDiffAt ℝ ∞ (θ t) u :=
    (sθ.contDiffAt (Ωo.mem_nhds ⟨ht,mem_univ _⟩)).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have representation (t u) : X t u=(‖X t u‖:ℂ)*axis (θ t u) :=
    position_from_updated_phase (nz s hs u) (base u)
  have drift (t) (ht:t∈U) (u) : θ t (u+P)=θ t u+A := updated_phase_drift (xp t ht.2) (xp s hs.2) shift u
  have orientation (t) (ht:t∈U) (u) : 0<deriv (θ t) u :=
    phase_derivative_sign (nz t ht u) ((sx t ht).differentiable (by simp) _)
      ((slice t ht u).differentiableAt (by simp)) (representation t) (win t ht.1 s hs.1 u).2
  have inj (t) (ht:t∈U) := (strictMono_of_deriv_pos (orientation t ht)).injective
  have onto (t) (ht:t∈U) := surjective_of_phase_drift
    (continuous_iff_continuousAt.mpr (fun u=>(slice t ht u).continuousAt)) hp ha (drift t ht)
  let g := fun t=>Function.invFun (θ t)
  have left (t) (ht:t∈U) : Function.LeftInverse (g t) (θ t) := Function.leftInverse_invFun (inj t ht)
  have right (t) (ht:t∈U) : Function.RightInverse (g t) (θ t) := Function.rightInverse_invFun (onto t ht)
  have sg := joint_smooth_phase_inverse uo sθ (fun t ht u=>(orientation t ht u).ne') left right
  let r:=fun t y=>‖X t (g t y)‖
  have sr : ContDiffOn ℝ ∞ (Function.uncurry r) Ω := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    have cp : ContDiffAt ℝ ∞ (fun w:ℝ×ℝ=>X w.1 (g w.1 w.2)) z :=
      ContDiffAt.comp (g:=Function.uncurry X) (f:=fun w:ℝ×ℝ=>(w.1,g w.1 w.2)) z
        (sat z.1 hz.1.2 (g z.1 z.2)) (contDiffAt_fst.prodMk (sg.contDiffAt (Ωo.mem_nhds hz)))
    exact cp.norm ℝ (nz z.1 hz.1 _)
  have gd (t) (ht:t∈U) (y) : g t (y+A)=g t y+P := by
    apply inj t ht
    rw [right t ht,drift t ht,right t ht]
  refine ⟨U,uo,tu,fun _ h=>h.2,⟨⟨θ,g,r,sθ,sg,sr,orientation,drift,gd,?_,?_,left,right,?_⟩⟩⟩
  · intro t ht y
    change ‖X t (g t (y+A))‖=‖X t (g t y)‖
    rw [gd t ht,xp t ht.2]
  · intro t ht y
    exact norm_pos_iff.mpr (nz t ht _)
  · intro t ht y
    simpa only [right t ht y,r] using representation t (g t y)

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.extend_material_polar_chart

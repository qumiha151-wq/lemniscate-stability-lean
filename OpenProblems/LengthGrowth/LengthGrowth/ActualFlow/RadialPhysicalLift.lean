import LengthGrowth.ActualFlow.RadialGlobalPhase

noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener

private def unitDirection (z:ℂ) (nz:z≠0) : Circle where
  val:=z/(‖z‖:ℂ)
  property:=mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr nz)])

theorem physical_global_lift {P A:ℝ} (X:ℝ×ℝ→ℂ) (cx:Continuous X) (nz:∀z,X z≠0)
    (xp:∀t,Function.Periodic (fun u=>X (t,u)) P) (φ:ℝ→ℝ) (cφ:Continuous φ)
    (initial:∀u,X (0,u)=(‖X (0,u)‖:ℂ)*axis (φ u)) (drift:∀u,φ (u+P)=φ u+A) :
    ∃θ:C(ℝ×ℝ,ℝ),(∀u,θ (0,u)=φ u) ∧ (∀z,X z=(‖X z‖:ℂ)*axis (θ z)) ∧
      ∀t u,θ (t,u+P)=θ (t,u)+A := by
  let p:C(ℝ×ℝ,Circle):=⟨fun z=>unitDirection (X z) (nz z),
    Continuous.subtype_mk (cx.div (Complex.continuous_ofReal.comp cx.norm)
      (fun z=>Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz z)))) _⟩
  have at0 u : Circle.exp (φ u)=p (0,u) := by
    apply Subtype.ext
    change axis (φ u)=X (0,u)/(‖X (0,u)‖:ℂ)
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz _)))).mpr
    rw [mul_comm]
    exact (initial u).symm
  have pp t : Function.Periodic (fun u=>p (t,u)) P := by
    intro u
    apply Subtype.ext
    change X (t,u+P)/(‖X (t,u+P)‖:ℂ)=X (t,u)/(‖X (t,u)‖:ℂ)
    rw [show X (t,u+P)=X (t,u) from xp t u]
  obtain ⟨θ,start,over,shift⟩:=global_lift_with_drift p φ cφ at0 pp drift
  refine ⟨θ,start,?_,shift⟩
  intro z
  have eq:=congrArg (fun w:Circle=>(w:ℂ)) (over z)
  change axis (θ z)=X z/(‖X z‖:ℂ) at eq
  rw [eq]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz z))]

theorem smooth_of_continuous_angular_lift {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X:E→ℂ} {θ:E→ℝ} {x:E} (sX:ContDiffAt ℝ ∞ X x) (cθ:ContinuousAt θ x) (nx:X x≠0)
    (rep:∀ᶠ u in 𝓝 x,X u=(‖X u‖:ℂ)*axis (θ u)) : ContDiffAt ℝ ∞ θ x := by
  let B:=fun u=>updatedPhase (X u) (X x) (θ x)
  have sB:ContDiffAt ℝ ∞ B x := smooth_phase_update sX contDiffAt_const contDiffAt_const
    (by simpa using norm_pos_iff.mpr nx)
  have b0:B x=θ x := by simp [B,updatedPhase,div_self nx]
  obtain ⟨U,uo,hu,one⟩:=Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective (θ x)
  have bU:=sB.continuousAt.eventually (uo.mem_nhds (b0 ▸ hu))
  apply sB.congr_of_eventuallyEq
  filter_upwards [rep,bU,cθ.eventually (uo.mem_nhds hu),sX.continuousAt.eventually_ne nx] with u r hb hθ nu
  apply one hθ hb
  apply Subtype.ext
  change axis (θ u)=axis (B u)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nu))
  exact r.symm.trans (position_from_updated_phase nx rep.self_of_nhds)

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.physical_global_lift

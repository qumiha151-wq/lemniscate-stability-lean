import LengthGrowth.ActualFlow.RadialPhaseUpdate
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import LengthGrowth.ActualFlow.ArclengthCoordinate

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace LengthGrowth.RadialWiener

private def shear (a b : ℝ) (hb : b≠0) : (ℝ×ℝ) ≃L[ℝ] (ℝ×ℝ) where
  toFun := fun z=>(z.1,a*z.1+b*z.2)
  invFun := fun z=>(z.1,(z.2-a*z.1)/b)
  left_inv := by intro z; ext <;> simp [hb]
  right_inv := by
    intro z
    apply Prod.ext
    · rfl
    · change a*z.1+b*((z.2-a*z.1)/b)=z.2
      field_simp
      ring
  map_add' := by intro z w; ext <;> simp; ring
  map_smul' := by intro r z; ext <;> simp; ring
  continuous_toFun := continuous_fst.prodMk
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    ((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const b)

theorem surjective_of_phase_drift {f : ℝ → ℝ} {P A : ℝ} (c : Continuous f) (hp : 0<P) (ha : 0<A)
    (shift : ∀ x, f (x+P)=f x+A) : Function.Surjective f := by
  have pp : Function.Periodic (fun x=>f x-(A/P)*x) P := by
    intro x
    dsimp
    rw [shift,mul_add,div_mul_cancel₀ A hp.ne']
    ring
  have ce : Continuous (fun x=> f x-(A/P)*x) := c.sub (continuous_const.mul continuous_id)
  obtain ⟨B,_,bound⟩ := (pp.isBounded_of_continuous hp.ne' ce).exists_pos_norm_le
  have both x : -B≤f x-(A/P)*x ∧ f x-(A/P)*x≤B :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using bound _ (mem_range_self x))
  have slope := div_pos ha hp
  apply c.surjective
  · apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨(b+B)/(A/P),fun x hx=>?_⟩
    have key := (div_le_iff₀ slope).mp hx
    nlinarith [(both x).1]
  · apply tendsto_atBot_atBot.mpr
    intro b
    refine ⟨(b-B)/(A/P),fun x hx=>?_⟩
    have key := (le_div_iff₀ slope).mp hx
    nlinarith [(both x).2]

theorem joint_smooth_phase_inverse {J : Set ℝ} (jo : IsOpen J) {θ g : ℝ → ℝ → ℝ}
    (sθ : ContDiffOn ℝ ∞ (Function.uncurry θ) (J ×ˢ (univ:Set ℝ)))
    (nz : ∀t∈J,∀u,deriv (θ t) u ≠ 0)
    (left : ∀t∈J,∀u,g t (θ t u)=u) (right : ∀t∈J,∀y,θ t (g t y)=y) :
    ContDiffOn ℝ ∞ (Function.uncurry g) (J ×ˢ (univ:Set ℝ)) := by
  let Ω := J ×ˢ (univ:Set ℝ)
  let F := fun z:ℝ×ℝ=>(z.1,θ z.1 z.2)
  let G := fun z:ℝ×ℝ=>(z.1,g z.1 z.2)
  have Ωo : IsOpen Ω := jo.prod isOpen_univ
  have sm : ContDiffOn ℝ ∞ F Ω := contDiffOn_fst.prodMk sθ
  intro y hy
  let z:=G y
  have hz : z∈Ω := ⟨hy.1,mem_univ _⟩
  have image : F z=y := Prod.ext rfl (right _ hy.1 y.2)
  have sF : ContDiffAt ℝ ∞ F z := sm.contDiffAt (Ωo.mem_nhds hz)
  let L := fderiv ℝ (Function.uncurry θ) z
  have dL : HasFDerivAt (Function.uncurry θ) L z :=
    ((sθ.contDiffAt (Ωo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  let a := L (1,0)
  let b := L (0,1)
  have db : HasDerivAt (θ z.1) b z.2 := by
    exact dL.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
  have nb : b≠0 := db.deriv ▸ nz _ hz.1 _
  let e:=shear a b nb
  have derivative : HasFDerivAt F (e : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)) z := by
    apply ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk dL).congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    change (w.1,L w)=(w.1,a*w.1+b*w.2)
    refine Prod.ext rfl ?_
    change L w=a*w.1+b*w.2
    calc
      L w = L (w.1 • (1,0) + w.2 • (0,1)) := congrArg L (by ext <;> simp)
      _ = _ := by
        rw [map_add,map_smul,map_smul]
        change w.1*a+w.2*b=a*w.1+b*w.2
        ring
  have nn : (∞:WithTop ℕ∞)≠0 := by decide
  have inv : ∀ᶠ u in 𝓝 z,G (F u)=u := by
    filter_upwards [Ωo.mem_nhds hz] with u hu
    exact Prod.ext rfl (left _ hu.1 u.2)
  have agree : G=ᶠ[𝓝 (F z)] sF.localInverse derivative nn :=
    (sF.hasStrictFDerivAt' derivative nn).localInverse_unique inv
  have joint : ContDiffAt ℝ ∞ G y:=image ▸ (sF.to_localInverse derivative nn).congr_of_eventuallyEq agree
  exact (contDiffAt_snd.comp y joint).contDiffWithinAt

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.joint_smooth_phase_inverse

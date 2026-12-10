import LengthGrowth.ActualFlow.RadialLocalSpectra
import LengthGrowth.ActualFlow.RadialSmoothEvolution

noncomputable section
open Set Filter
open scoped Topology ContDiff
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

private theorem jets_on {J:Set ℝ} (jo:IsOpen J) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → ℝ → E} (sh : ContDiffOn ℝ ∞ (Function.uncurry h) (J ×ˢ (univ:Set ℝ))) (j:ℕ) :
    ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>iteratedDeriv j (h z.1) z.2) (J ×ˢ (univ:Set ℝ)) := by
  induction j with
  | zero =>
    apply sh.congr
    rintro ⟨t,x⟩ _
    simp only [iteratedDeriv_zero,Function.uncurry_apply_pair]
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using joint_smooth_deriv_space jo (f:=fun t=>iteratedDeriv j (h t)) ih

theorem actual_forcing_on {J:Set ℝ} (jo:IsOpen J) (m:ℝ) {h:ℝ→ℝ→ℝ}
    (sh:ContDiffOn ℝ ∞ (Function.uncurry h) (J ×ˢ (univ:Set ℝ))) (pos:∀t∈J,∀x,0<1+h t x) :
    ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>actualForcing m (h z.1) z.2) (J ×ˢ (univ:Set ℝ)) := by
  let Ω:=J ×ˢ (univ:Set ℝ)
  let K:=fun (j:ℕ) (z:ℝ×ℝ)=>realJet m (h z.1) j z.2
  have sk (j:ℕ) : ContDiffOn ℝ ∞ (K j) Ω := contDiffOn_const.mul (jets_on jo sh j)
  have p (z:ℝ×ℝ) (hz:z∈Ω) : 0<1+K 0 z := by simpa [K,realJet] using pos z.1 hz.1 z.2
  have W (z:ℝ×ℝ) (hz:z∈Ω) : 0<speedSq (1+K 0 z) (K 1 z) := by unfold speedSq;nlinarith [sq_pos_of_pos (p z hz),sq_nonneg (K 1 z)]
  have num : ContDiffOn ℝ ∞ (fun z=>forceNum (1+K 0 z) (K 1 z) (K 2 z) (K 3 z) (K 4 z)) Ω := by
    have k0:=sk 0
    have k1:=sk 1
    have k2:=sk 2
    have k3:=sk 3
    have k4:=sk 4
    dsimp only [forceNum,curvatureNum,curvatureNum₁,curvatureNum₂,speedSq,speedSq₁,speedSq₂]
    fun_prop
  have den : ContDiffOn ℝ ∞ (fun z=>2*(1+K 0 z)*(speedSq (1+K 0 z) (K 1 z))^4) Ω := by unfold speedSq;fun_prop
  have q := num.div den (fun z hz=>mul_ne_zero (mul_ne_zero (by norm_num) (p z hz).ne') (pow_ne_zero _ (W z hz).ne'))
  exact (q.sub ((contDiffOn_const.add (sk 0)).div_const 2)).sub
    ((((sk 4).neg.sub (contDiffOn_const.mul (sk 2))).sub (contDiffOn_const.mul (sk 0))))

theorem moment_trapped_on_chart {J:Set ℝ} (jo:IsOpen J) {T m:ℝ} (ht:0≤T) (hm:0<m)
    (inside:Icc 0 T ⊆ J) (h:ℝ→ℝ→ℝ)
    (sh:ContDiffOn ℝ ∞ (Function.uncurry h) (J ×ˢ (univ:Set ℝ)))
    (p:∀t∈J,Function.Periodic (h t) period) (pos:∀t∈J,∀x,0<1+h t x)
    (pde:∀t∈Ioo 0 T,∀x∈Icc 0 period,HasDerivAt (fun s=>h s x)
      (radialRhs (realJet m (h t) 0 x) (realJet m (h t) 1 x) (realJet m (h t) 2 x)
        (realJet m (h t) 3 x) (realJet m (h t) 4 x)) t)
    (init:moment m 1 (complexify (h 0))<basinRadius) :
    ∀t∈Icc 0 T,moment m 1 (complexify (h t))≤moment m 1 (complexify (h 0)) := by
  let H:=fun t=>complexify (h t)
  let N:=fun t=>complexify (actualForcing m (h t))
  let Ω:=J ×ˢ (univ:Set ℝ)
  have sH:ContDiffOn ℝ ∞ (Function.uncurry H) Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn sh
  have sN:ContDiffOn ℝ ∞ (Function.uncurry N) Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn (actual_forcing_on jo m sh pos)
  have pH t (ht:t∈J) : Function.Periodic (H t) period := fun x=>congrArg Complex.ofReal (p t ht x)
  have pN t (ht:t∈J) : Function.Periodic (N t) period := fun x=>congrArg Complex.ofReal (actual_forcing_periodic m (p t ht) x)
  have window : Icc 0 T ×ˢ (univ:Set ℝ)⊆Ω := fun _ hz=>⟨inside hz.1,hz.2⟩
  have regs {G:ℝ→ℝ→ℂ} (sg:ContDiffOn ℝ ∞ (Function.uncurry G) Ω)
      (pg:∀t∈J,Function.Periodic (G t) period) (j:ℕ) :=
    local_spectral_regularity hm ht j G (sg.continuousOn.mono window)
      (fun _ z=>joint_smooth_space_slice sg (inside z)) (fun t z=>pg t (inside z))
      ((jets_on (h:=G) jo sg (j+2)).continuousOn.mono window)
  have rH:=regs sH pH 1
  have rN:=regs sN pN 1
  simp only [pow_one] at rH rN
  have incl : Ioo 0 T ⊆ J := fun _ e=>inside ⟨e.1.le,e.2.le⟩
  have dom : Ioo 0 T ×ˢ Icc 0 period ⊆ Ω := fun _ z=>⟨incl z.1,mem_univ _⟩
  have rhs : ContinuousOn (fun z:ℝ×ℝ=>radialTimeRhs m (N z.1) (H z.1) z.2) Ω := by
    have c4 := (jets_on (h:=H) jo sH 4).continuousOn.const_smul ((1/m)^4:ℝ)
    have c2 := (jets_on (h:=H) jo sH 2).continuousOn.const_smul ((5/2:ℝ)*(1/m)^2)
    have c0 := sH.continuousOn.const_smul (2:ℝ)
    apply (((sN.continuousOn.sub c4).sub c2).sub c0).congr
    rintro ⟨t,x⟩ _
    rfl
  have eqn t (z:t∈Ioo 0 T) x (hx:x∈Icc 0 period) :
      HasDerivAt (fun s=>H s x) (radialTimeRhs m (N t) (H t) x) t := by
    change HasDerivAt (fun s=>H s x) (radialTimeRhs m (complexify (actualForcing m (h t))) (complexify (h t)) x) t
    rw [projected_rhs_real m (h t) (joint_smooth_space_slice sh (incl z))]
    exact (pde t z x hx).ofReal_comp
  have ode n t (z:t∈Ioo 0 T) := project_radial_pde (I:=Ioo 0 T) (t:=t) m isOpen_Ioo (sH.continuousOn.mono dom)
    (rhs.mono dom) (fun _ a=>(joint_smooth_space_slice sN (incl a)).continuous) (fun t a=>pH t (incl a))
    (fun _ a=>joint_smooth_space_slice sH (incl a)) eqn z n
  have bound t (z:t∈Ioo 0 T) (small:seriesMass (fun i=>weight (coverFreq m i)) (coefficients H) t<basinRadius) :
      seriesMass (fun i=>weight (coverFreq m i)) (coefficients N) t≤seriesMass (fun i=>weight (coverFreq m i)^5) (coefficients H) t/512 := by
    simpa only [moment,pow_one,seriesMass,coefficients,H,N] using actual_force_small hm (h t)
      (joint_smooth_space_slice sh (incl z)) (p t (incl z)) (by simpa only [moment,pow_one,H,coefficients,seriesMass] using small.le)
  simpa only [moment,pow_one,seriesMass,coefficients,H] using spectrum_slab_trapping (coverFreq m) (coefficients H)
    (coefficients N) ht rH (regs sH pH 5) rN (by simpa only [moment,pow_one,H,coefficients,seriesMass] using init) ode bound

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.moment_trapped_on_chart

import LengthGrowth.ActualFlow.RadialLocalTrapping

noncomputable section
open Set Filter
open scoped Topology ContDiff
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.Coefficients

theorem initial_slope_trace_from_three_jets {T m:ℝ} (ht:0<T) (hm:0<m) (h:ℝ→ℝ→ℝ)
    (joint:ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ (univ:Set ℝ)))
    (third:ContinuousOn (fun z:ℝ×ℝ=>iteratedDeriv 3 (h z.1) z.2) (Icc 0 T ×ˢ (univ:Set ℝ)))
    (s:∀t∈Icc 0 T,ContDiff ℝ ∞ (h t)) (p:∀t∈Icc 0 T,Function.Periodic (h t) period) :
    Tendsto (fun t=>moment m 1 (complexify (h t))) (𝓝[>] 0) (𝓝 (moment m 1 (complexify (h 0)))) := by
  let H:=fun t=>complexify (h t)
  have c : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ (univ:Set ℝ)) := Complex.continuous_ofReal.comp_continuousOn joint
  have k : ContinuousOn (fun z:ℝ×ℝ=>iteratedDeriv (1+2) (H z.1) z.2) (Icc 0 T ×ˢ (univ:Set ℝ)) := by
    apply (Complex.continuous_ofReal.comp_continuousOn third).congr
    intro z hz
    exact congrFun (iterated_complexify (h z.1) (s z.1 hz.1) 3) z.2
  have r := local_spectral_regularity hm ht.le 1 H c (fun t ht=>Complex.ofRealCLM.contDiff.comp (s t ht))
    (fun t ht x=>congrArg Complex.ofReal (p t ht x)) k
  have at0:=r.mass 0 (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,ht.le⟩)
  have le : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 T] 0 := by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds ht)] with z hp hT
    exact ⟨hp.le,hT.le⟩
  exact at0.tendsto.mono_left le

/-- Restarting just inside a forward solution only needs the one-sided
initial slope-mass trace. The forcing and higher derivatives need not
extend to negative times or to the initial slice. -/
theorem trapped_from_initial_trace {T m:ℝ} (ht:0<T) (hm:0<m)
    {J:Set ℝ} (jo:IsOpen J) (inside:Ioc 0 T⊆J) (h:ℝ→ℝ→ℝ)
    (sh:ContDiffOn ℝ ∞ (Function.uncurry h) (J ×ˢ (univ:Set ℝ)))
    (p:∀t∈J,Function.Periodic (h t) period) (pos:∀t∈J,∀x,0<1+h t x)
    (pde:∀t∈Ioo 0 T,∀x∈Icc 0 period,HasDerivAt (fun s=>h s x)
      (radialRhs (realJet m (h t) 0 x) (realJet m (h t) 1 x) (realJet m (h t) 2 x)
        (realJet m (h t) 3 x) (realJet m (h t) 4 x)) t)
    (trace:Tendsto (fun t=>moment m 1 (complexify (h t))) (𝓝[>] 0) (𝓝 (moment m 1 (complexify (h 0)))))
    (init:moment m 1 (complexify (h 0))<basinRadius) :
    moment m 1 (complexify (h T))≤moment m 1 (complexify (h 0)) := by
  have before : ∀ᶠ a:ℝ in 𝓝[>] 0,a<T := nhdsWithin_le_nhds (Iio_mem_nhds ht)
  apply ge_of_tendsto trace
  filter_upwards [self_mem_nhdsWithin,before,trace.eventually (Iio_mem_nhds init)] with a pa at' ia
  let shift:=fun u:ℝ=>a+u
  let K:=shift ⁻¹' J
  have ko:IsOpen K:=jo.preimage (continuous_const.add continuous_id)
  let g:=fun u=>h (shift u)
  have win : Icc 0 (T-a) ⊆ K := by
    intro v hv
    change a+v∈J
    exact inside ⟨by linarith [hv.1,show 0<a from pa],by linarith [hv.2]⟩
  have sg : ContDiffOn ℝ ∞ (Function.uncurry g) (K ×ˢ (univ:Set ℝ)) := by
    exact sh.comp (((contDiffOn_const.add contDiffOn_fst).prodMk contDiffOn_snd) :
      ContDiffOn ℝ ∞ (fun z:ℝ×ℝ=>(a+z.1,z.2)) (K ×ˢ (univ:Set ℝ))) (fun _ hz=>⟨hz.1,hz.2⟩)
  have eqn v (hv:v∈Ioo 0 (T-a)) x (hx:x∈Icc 0 period) : HasDerivAt (fun s=>g s x)
      (radialRhs (realJet m (g v) 0 x) (realJet m (g v) 1 x) (realJet m (g v) 2 x)
        (realJet m (g v) 3 x) (realJet m (g v) 4 x)) v := by
    have z : a+v∈Ioo 0 T := ⟨by linarith [hv.1,show 0<a from pa],by linarith [hv.2]⟩
    simpa only [g,shift,Function.comp_def,mul_one] using (pde (a+v) z x hx).comp v ((hasDerivAt_id v).const_add a)
  have ini : moment m 1 (complexify (g 0))<basinRadius := by simpa only [g,shift,add_zero] using ia
  have final : T-a∈Icc 0 (T-a) := ⟨sub_nonneg.mpr at'.le,le_rfl⟩
  have est := moment_trapped_on_chart ko final.1 hm win g sg (fun _ h=>p _ h) (fun _ h=>pos _ h) eqn ini _ final
  simpa only [g,shift,add_zero,show a+(T-a)=T by ring] using est

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.trapped_from_initial_trace

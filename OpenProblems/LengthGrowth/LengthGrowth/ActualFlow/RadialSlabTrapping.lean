import LengthGrowth.ActualFlow.RadialTimeIntegral
import LengthGrowth.ActualFlow.RadialInitialLength

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Interval
namespace LengthGrowth.RadialWiener

/-- First-exit estimates on a finite chart interval. No continuation of
the equation or the norm beyond T is assumed. -/
theorem finite_initial_trapping {T ε : ℝ} (hT : 0≤T) {M : ℝ → ℝ}
    (cm : ContinuousOn M (Icc 0 T)) (initial : M 0<ε)
    (localDrop : ∀v∈Icc 0 T,(∀x∈Ioo 0 v,M x<ε)→M v≤M 0) :
    ∀ t∈Icc 0 T,M t≤M 0 := by
  let time := fun x:ℝ=>min T (max x 0)
  let f := fun x => M (time x)
  have maps (x) : time x ∈ Icc 0 T := ⟨le_min hT (le_max_right ..),min_le_left ..⟩
  have cf : Continuous f := cm.comp_continuous (continuous_const.min (continuous_id.max continuous_const)) maps
  have same {x} (hx : x∈Icc 0 T) : f x=M x := by simp [f,time,hx.1,hx.2]
  have stay (t) (ht:t∈Icc 0 T) : M t<ε := by
    by_contra! high
    let K := Icc 0 t ∩ f ⁻¹' Ici ε
    have compact : IsCompact K := isCompact_Icc.inter_right (isClosed_Ici.preimage cf)
    have tK : t∈K := ⟨⟨ht.1,le_rfl⟩,by simpa only [mem_preimage,mem_Ici,same ht] using high⟩
    obtain ⟨v,hv⟩ := compact.exists_isLeast ⟨t,tK⟩
    have bv : v∈Icc 0 T := ⟨hv.1.1.1,hv.1.1.2.trans ht.2⟩
    have before (x) (hx:x∈Ioo 0 v) : M x<ε := by
      by_contra! wh
      have bx : x∈Icc 0 T := ⟨hx.1.le,hx.2.le.trans bv.2⟩
      have key : x∈K := ⟨⟨hx.1.le,hx.2.le.trans hv.1.1.2⟩,by simpa only [mem_preimage,mem_Ici,same bx] using wh⟩
      exact hx.2.not_ge (hv.2 key)
    have peak : ε≤M v := by simpa only [mem_preimage,mem_Ici,same bv] using hv.1.2
    exact initial.not_ge (peak.trans (localDrop v bv before))
  intro t ht
  exact localDrop t ht (fun x hx => stay x ⟨hx.1.le,hx.2.le.trans ht.2⟩)

structure SlabSeries {ι : Type*} (w : ι → ℝ) (C : ι → ℝ → ℂ) (T : ℝ) : Prop where
  mode : ∀ i, ContinuousOn (C i) (Icc 0 T)
  mass : ContinuousOn (seriesMass w C) (Icc 0 T)
  initial : Summable (fun i => w i*‖C i 0‖)
  integrated : ∀ v∈Icc 0 T, Summable (fun i=>w i*(∫ t in 0..v, ‖C i t‖))

/-- An individual smooth chart interval inherits the initial weighted slope
mass. The ODE and the force bound are needed only in its interior. -/
theorem spectrum_slab_trapping {ι : Type*} [Countable ι] (freq : ι → ℝ) (C G : ι → ℝ → ℂ)
    {T : ℝ} (hT : 0≤T)
    (hc : SlabSeries (fun i => weight (freq i)) C T)
    (hc5 : SlabSeries (fun i => weight (freq i)^5) C T)
    (hg : SlabSeries (fun i => weight (freq i)) G T)
    (init : seriesMass (fun i=>weight (freq i)) C 0<basinRadius)
    (ode : ∀i t,t∈Ioo 0 T → HasDerivAt (C i) (G i t-symbol (freq i) • C i t) t)
    (force : ∀t∈Ioo 0 T,seriesMass (fun i=>weight (freq i)) C t<basinRadius →
      seriesMass (fun i=>weight (freq i)) G t≤seriesMass (fun i=>weight (freq i)^5) C t/512) :
    ∀t∈Icc 0 T,seriesMass (fun i=>weight (freq i)) C t≤seriesMass (fun i=>weight (freq i)) C 0 := by
  let w := fun i => weight (freq i)
  have wp (i) : 0≤w i := by dsimp [w,weight]; positivity
  apply finite_initial_trapping hT hc.mass init
  intro v hv small
  have sub : Icc 0 v ⊆ Icc 0 T := Icc_subset_Icc_right hv.2
  have ins (t) (ht : t∈Ioo 0 v) : t∈Ioo 0 T := ⟨ht.1,ht.2.trans_le hv.2⟩
  have cc (i) := (hc.mode i).mono sub
  have gc (i) := (hg.mode i).mono sub
  have absorption : (∑'i,w i * ∫ t in 0..v, ‖G i t‖) ≤ (∑'i,w i^5 * ∫ t in 0..v, ‖C i t‖)/512 := by
    rw [← mode_time_integral w wp G hv.1 gc (hg.integrated v hv),
      ← mode_time_integral (fun i=>w i^5) (fun i=>pow_nonneg (wp i) _) C hv.1 cc (hc5.integrated v hv)]
    change (∫ t in 0..v,seriesMass w G t)≤(∫ t in 0..v,seriesMass (fun i=>w i^5) C t)/512
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hv.1 ((hg.mass.mono sub).intervalIntegrable_of_Icc hv.1)
      (((hc5.mass.mono sub).intervalIntegrable_of_Icc hv.1).div_const _)
    exact fun t ht=>force t (ins t ht) (small t ht)
  have budget := slope_mass_budget freq C G hv.1 cc gc (fun i t ht=>ode i t (ins t ht)) hc.initial (hg.integrated v hv) absorption
  change seriesMass w C v+(∫ t in 0..v,seriesMass w C t)/512≤seriesMass w C 0 at budget
  have nn : 0≤∫ t in 0..v,seriesMass w C t := intervalIntegral.integral_nonneg hv.1
    (fun _ _=>tsum_nonneg (fun i=>mul_nonneg (wp i) (norm_nonneg _)))
  linarith

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.finite_initial_trapping
#print axioms LengthGrowth.RadialWiener.spectrum_slab_trapping

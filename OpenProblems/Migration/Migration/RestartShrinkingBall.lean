import Migration.RestartShrinkingSpectrum

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel

/-- One positive common horizon, valid even for every smaller closed time
interval, for the actual trajectory bound and both Picard inequalities. -/
theorem common_prefix_interval {H R:ℝ} (hH:0<H) (x:Spectrum H)
    (margin:‖initialTrace hH.le x‖<R) :
    ∃δ:ℝ,0<δ ∧ ∃leH:δ≤H, ∀a:ℝ,∀_ha:0<a,∀haδ:a≤δ,
      ‖prefixSpectrum (haδ.trans leH) x‖<R ∧
      ‖initialTrace hH.le x‖+(a+Real.sqrt a)*((7*R^3+R^5)/2)≤R ∧
      (a+Real.sqrt a)*((21*R^2+5*R^4)/2)<1 := by
  let d:=initialTrace hH.le x
  let M:=(7*R^3+R^5)/2
  let K:=(21*R^2+5*R^4)/2
  have ball:= (tendsto_prefix_norm hH.le x).eventually (gt_mem_nhds margin)
  have cr : Continuous (fun a:ℝ=>‖d‖+(a+Real.sqrt a)*M) := by fun_prop
  have cs : Continuous (fun a:ℝ=>(a+Real.sqrt a)*K) := by fun_prop
  have room : ∀ᶠ a:ℝ in 𝓝[>] 0, ‖d‖+(a+Real.sqrt a)*M<R :=
    (cr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using margin))
  have small : ∀ᶠ a:ℝ in 𝓝[>] 0,(a+Real.sqrt a)*K<1 :=
    (cs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simp))
  obtain ⟨b,hb,hall⟩:= (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hH).mp (ball.and (room.and small))
  refine ⟨b/2,half_pos hb.1,(half_le_self hb.1.le).trans hb.2,?_⟩
  intro a ha haδ
  have leH : a≤H:=haδ.trans ((half_le_self hb.1.le).trans hb.2)
  have inside:=hall (show a∈Ioo 0 b from ⟨ha,lt_of_le_of_lt haδ (half_lt_self hb.1)⟩)
  obtain ⟨normCut,hroom,hsmall⟩:=inside
  change ‖prefixSpectrum (projIcc 0 H hH.le a).2.2 x‖<R at normCut
  rw [projIcc_of_mem hH.le (show a∈Icc 0 H from ⟨ha.le,leH⟩)] at normCut
  exact ⟨normCut,le_of_lt hroom,hsmall⟩

namespace PhysicalModes.SmoothSlab
variable {H a : ℝ}

/-- Restriction of the actual angle field without changing its time or space coordinates. -/
def timePrefix (c:SmoothSlab H) (leH:a≤H) : SmoothSlab a := by
  let j : Icc (0:ℝ) a × ℝ → Icc (0:ℝ) H × ℝ := fun z=>(prefixTime leH z.1,z.2)
  have cj : Continuous j := ((prefixTime leH).continuous.comp continuous_fst).prodMk continuous_snd
  let f : Icc (0:ℝ) H × ℝ → ℂ := fun z=>iteratedDeriv 4 (c.angle z.1) z.2
  have cf : Continuous f := c.continuousFourth
  have cc : Continuous (f ∘ j) := cf.comp cj
  exact ⟨fun t=>c.angle (prefixTime leH t),c.continuous.comp cj,
    fun t=>c.periodic (prefixTime leH t),fun t=>c.smooth (prefixTime leH t),cc⟩

@[simp] theorem prefix_spectrum (c:SmoothSlab H) (leH:a≤H) :
    (c.timePrefix leH).spectrum=prefixSpectrum leH c.spectrum := by
  apply Subtype.ext;funext n
  apply ContinuousMap.ext;intro t
  rfl

@[simp] theorem prefix_initial (c:SmoothSlab H) (ha:0<a) (leH:a≤H) :
    (c.timePrefix leH).initialData ha=c.initialData (ha.trans_le leH) := by
  apply Subtype.ext;funext n
  rfl

@[simp] theorem initialTrace_spectrum (c:SmoothSlab H) (hH:0<H) :
    initialTrace hH.le c.spectrum=c.initialData hH := by
  apply Subtype.ext;funext n
  rfl

theorem trajectory_common_interval (c:SmoothSlab H) (hH:0<H) {R:ℝ} (margin:‖c.initialData hH‖<R) :
    ∃δ:ℝ,0<δ ∧ ∃leH:δ≤H, ∀a:ℝ,∀_ha:0<a,∀haδ:a≤δ,
      ‖(c.timePrefix (haδ.trans leH)).spectrum‖<R ∧
      ‖c.initialData hH‖+(a+Real.sqrt a)*((7*R^3+R^5)/2)≤R ∧
      (a+Real.sqrt a)*((21*R^2+5*R^4)/2)<1 := by
  obtain ⟨δ,hd,lh,all⟩:=common_prefix_interval hH c.spectrum margin
  refine ⟨δ,hd,lh,?_⟩
  intro a ha leδ
  obtain ⟨ball,room,small⟩:=all a ha leδ
  rw [prefix_spectrum]
  rw [initialTrace_spectrum c hH] at room
  exact ⟨ball,room,small⟩

end PhysicalModes.SmoothSlab
end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab.trajectory_common_interval

import Migration.RestartGaugeUnique

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open PhysicalModes
namespace GaugedLaunch

private theorem initial_of_continuity {h:ℝ} {hh:0<h} {c:SmoothSlab h} (G:GaugedLaunch c hh)
    (at_zero:∀s,ContinuousWithinAt (fun t=>G.θ (G.clock t) s) (Ici 0) 0) :
    c.angle ⟨0,le_rfl,hh.le⟩=fun s=>(G.θ (G.clock 0) s:ℂ) := by
  funext s
  have proj:Continuous (projIcc (0:ℝ) h hh.le):=continuous_projIcc
  have ce:Continuous (fun t=>c.extend hh t s) :=
    c.continuous.comp (proj.prodMk continuous_const)
  have limit:Tendsto (fun t=>(G.θ (G.clock t) s:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (G.θ (G.clock 0) s:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp ((at_zero s).mono Ioi_subset_Ici_self)
  have equal:(fun t=>c.extend hh t s)=ᶠ[𝓝[>] (0:ℝ)] (fun t=>(G.θ (G.clock t) s:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh)] with t pos bound
    exact congrFun (G.values t ⟨pos,bound⟩) s
  have z:=tendsto_nhds_unique (l:=𝓝[>] (0:ℝ)) ce.continuousAt.continuousWithinAt (limit.congr' equal.symm)
  simpa only [SmoothSlab.extend,projIcc_of_mem hh.le (show (0:ℝ)∈Icc 0 h from ⟨le_rfl,hh.le⟩)] using z

/-- Forward continuity at launch identifies the closed-slab traces. Equality
of the actual initial real angle lifts then implies their equality at every
point and time in a common positive native time interval. -/
theorem common_from_physical_initial {H K:ℝ} {hH:0<H} {hK:0<K} {c:SmoothSlab H} {e:SmoothSlab K}
    (G:GaugedLaunch c hH) (E:GaugedLaunch e hK)
    (g0:∀s,ContinuousWithinAt (fun t=>G.θ (G.clock t) s) (Ici 0) 0)
    (e0:∀s,ContinuousWithinAt (fun t=>E.θ (E.clock t) s) (Ici 0) 0)
    (same:∀s,G.θ (G.clock 0) s=E.θ (E.clock 0) s) :
    ∃a:ℝ,0<a ∧ a≤H ∧ a≤K ∧ ∀t∈Ioo 0 a,∀s,G.θ (G.clock t) s=E.θ (E.clock t) s := by
  have init:c.angle ⟨0,le_rfl,hH.le⟩=e.angle ⟨0,le_rfl,hK.le⟩ := by
    rw [G.initial_of_continuity g0,E.initial_of_continuity e0]
    funext s
    rw [same]
  obtain ⟨a,ha,ah,ak,_,eq⟩:=G.common_angle E init
  exact ⟨a,ha,ah,ak,eq⟩

end GaugedLaunch
end MigrationGeometry.RestartDuhamel.NativeGauge
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.GaugedLaunch.common_from_physical_initial

import Migration.RestartTimeWindow

noncomputable section
open Set Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel

/-- Any closed time window of a mild solution is the mild solution with
the actual left-endpoint trace as its new datum. -/
theorem window_fixed {H l u:ℝ} (hl:0≤l) (pu:0<u) (hu:l+u≤H) (hH:0<H)
    (d:Data) {x:Spectrum H} (fixed:picard hH d x=x) :
    let y:=windowSpectrum hl hu x
    picard pu (initialTrace pu.le y) y=y := by
  let y:=windowSpectrum hl hu x
  apply fixed_of_strong pu _ _ (fun _=>rfl)
  intro n t ht
  have big:l+t∈Ioo 0 H:=⟨add_pos_of_nonneg_of_pos hl ht.1,by linarith only [ht.2,hu]⟩
  have w:=strong_of_fixed hH d fixed n big
  have shift:HasDerivAt (fun q:ℝ=>l+q) 1 t:=by simpa using (hasDerivAt_id t).const_add l
  have dr:=w.scomp t shift
  have inter:=Ioo_subset_Icc_self ht
  rw [←window_rhs,window_value hl hu pu.le hH.le _ n inter,window_value hl hu pu.le hH.le _ n inter]
  apply (dr.congr_deriv (one_smul ℝ _)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
  exact window_value hl hu pu.le hH.le x n (Ioo_subset_Icc_self hz)

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.window_fixed

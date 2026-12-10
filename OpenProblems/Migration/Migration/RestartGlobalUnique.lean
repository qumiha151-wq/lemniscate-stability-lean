import Migration.RestartWindowFixed

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel

/-- Mild Fourier solutions with identical initial data agree throughout
    their common lifetime. Each short continuation uses the actual trace
    at the left endpoint, with no uniform contraction radius required. -/
theorem global_fixed_unique {H:ℝ} (hH:0<H) (d:Data) (x y:Spectrum H)
    (fx:picard hH d x=x) (fy:picard hH d y=y) : x=y := by
  let K:Set ℝ:={t|∀n:ℤ,IccExtend hH.le (x n) t=IccExtend hH.le (y n) t}
  have closed:IsClosed K:=by
    dsimp only [K]
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun n=>isClosed_eq (continuous_IccExtend_iff.mpr (x n).continuous)
      (continuous_IccExtend_iff.mpr (y n).continuous))
  have init:initialTrace hH.le x=initialTrace hH.le y:=
    (initialTrace_of_fixed hH d fx).trans (initialTrace_of_fixed hH d fy).symm
  have zero:(0:ℝ)∈K:=by
    intro n
    have o:(0:ℝ)∈Icc 0 H:=⟨le_rfl,hH.le⟩
    rw [IccExtend_of_mem _ _ o,IccExtend_of_mem _ _ o]
    exact congrArg (fun a:Data=>a n) init
  have all:Icc 0 H⊆K:=by
    apply (closed.inter isClosed_Icc).Icc_subset_of_forall_exists_gt zero
    intro l hl z hz
    let u:=min (z-l) (H-l)
    have pu:0<u:=lt_min (sub_pos.mpr hz) (sub_pos.mpr hl.2.2)
    have hu:l+u≤H:=by dsimp [u]; linarith only [min_le_right (z-l) (H-l)]
    have uz:l+u≤z:=by dsimp [u]; linarith only [min_le_left (z-l) (H-l)]
    let X:=windowSpectrum hl.2.1 hu x
    let Y:=windowSpectrum hl.2.1 hu y
    have start:initialTrace pu.le X=initialTrace pu.le Y:=by
      apply Subtype.ext; funext n
      have h:=hl.1 n
      have m:l∈Icc 0 H:=⟨hl.2.1,hl.2.2.le⟩
      rw [IccExtend_of_mem _ _ m,IccExtend_of_mem _ _ m] at h
      simpa [X,Y,initialTrace,windowSpectrum,windowTime] using h
    have fX:=window_fixed hl.2.1 pu hu hH d fx
    have fY:picard pu (initialTrace pu.le X) Y=Y:=by
      rw [start]; exact window_fixed hl.2.1 pu hu hH d fy
    obtain ⟨b,hb,bx,by',eq⟩:=common_solution_prefix pu pu _ X Y fX fY
    have m:l+b∈Icc 0 H:=⟨add_nonneg hl.2.1 hb.le,by linarith only [hu,bx]⟩
    refine ⟨l+b,?_,lt_add_of_pos_right _ hb,by linarith only [uz,bx]⟩
    intro n
    rw [IccExtend_of_mem _ _ m,IccExtend_of_mem _ _ m]
    exact congrArg (fun a:Spectrum b=>a n ⟨b,hb.le,le_rfl⟩) eq
  apply Subtype.ext; funext n; apply ContinuousMap.ext; intro t
  simpa only [IccExtend_of_mem _ _ t.property] using (all t.property n)

theorem common_spectrum {H J a:ℝ} (ha:0<a) (ah:a≤H) (aj:a≤J) (d:Data)
    (x:Spectrum H) (y:Spectrum J) (fx:picard (ha.trans_le ah) d x=x)
    (fy:picard (ha.trans_le aj) d y=y) : prefixSpectrum ah x=prefixSpectrum aj y :=
  global_fixed_unique ha d _ _ (prefix_fixed ha ah d fx) (prefix_fixed ha aj d fy)

namespace PhysicalModes.SmoothSlab

theorem common_angle_on {H J a:ℝ} (ha:0<a) (ah:a≤H) (aj:a≤J)
    (c:SmoothSlab H) (e:SmoothSlab J)
    (same:c.initialData (ha.trans_le ah)=e.initialData (ha.trans_le aj))
    (fc:picard (ha.trans_le ah) (c.initialData (ha.trans_le ah)) c.spectrum=c.spectrum)
    (fe:picard (ha.trans_le aj) (e.initialData (ha.trans_le aj)) e.spectrum=e.spectrum)
    (t:Icc (0:ℝ) a) : c.angle (prefixTime ah t)=e.angle (prefixTime aj t) := by
  rw [←same] at fe
  have eq:=common_spectrum ha ah aj _ _ _ fc fe
  have recon {B:ℝ} (g:SmoothSlab B) (leB:a≤B) :
      g.angle (prefixTime leB t)=AngularReality.reconstructedAngle (prefixSpectrum leB g.spectrum) t := by
    apply Field.angle_of_weighted_coeff
    · exact (g.smooth _).continuous
    · exact g.periodic _
    · intro n; rfl
  rw [recon c ah,recon e aj,eq]

end PhysicalModes.SmoothSlab
end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.global_fixed_unique

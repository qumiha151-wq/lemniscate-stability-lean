import Migration.RestartShrinkingBall
import Migration.RestartPrefixPicard
import Migration.RestartFieldInversion

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel

/-- Two fixed trajectories with the same initial datum, on possibly different
slabs, agree on one positive initial interval. No common ball is assumed. -/
theorem common_solution_prefix {H J:ℝ} (hH:0<H) (hJ:0<J) (d:Data)
    (x:Spectrum H) (y:Spectrum J) (fx:picard hH d x=x) (fy:picard hJ d y=y) :
    ∃a:ℝ,0<a ∧ ∃leH:a≤H, ∃leJ:a≤J,prefixSpectrum leH x=prefixSpectrum leJ y := by
  let R:=‖d‖+1
  have hr:0≤R:=by dsimp [R];positivity
  have mx:‖initialTrace hH.le x‖<R:=by rw [initialTrace_of_fixed hH d fx];dsimp [R];linarith
  have my:‖initialTrace hJ.le y‖<R:=by rw [initialTrace_of_fixed hJ d fy];dsimp [R];linarith
  obtain ⟨s,hs,sh,bx⟩:=common_prefix_interval hH x mx
  obtain ⟨t,ht,tj,by'⟩:=common_prefix_interval hJ y my
  let a:=min s t
  have ha:0<a:=lt_min hs ht
  have ah:a≤H:=(min_le_left _ _).trans sh
  have aj:a≤J:=(min_le_right _ _).trans tj
  obtain ⟨nx,room,small⟩:=bx a ha (min_le_left _ _)
  obtain ⟨ny,_,_⟩:=by' a ha (min_le_right _ _)
  rw [initialTrace_of_fixed hH d fx] at room
  refine ⟨a,ha,ah,aj,?_⟩
  exact (local_unique ha hr d room small).unique
    ⟨nx.le,prefix_fixed ha ah d fx⟩ ⟨ny.le,prefix_fixed ha aj d fy⟩

namespace PhysicalModes.SmoothSlab

/-- On a sufficiently short interval the actual smooth-slab spectrum is
itself the unique Picard fixed point in any prescribed ball with positive
initial margin. The norm and the two contraction conditions are derived. -/
theorem actual_unique_in_ball {H R:ℝ} (hH:0<H) (c:SmoothSlab H)
    (margin:‖c.initialData hH‖<R)
    (fixed:picard hH (c.initialData hH) c.spectrum=c.spectrum) :
    ∃a:ℝ,∃ha:0<a,∃leH:a≤H,
      ‖(c.timePrefix leH).spectrum‖<R ∧
      picard ha (c.initialData hH) (c.timePrefix leH).spectrum=(c.timePrefix leH).spectrum ∧
      ∀y:Spectrum a,‖y‖≤R→picard ha (c.initialData hH) y=y→y=(c.timePrefix leH).spectrum := by
  obtain ⟨a,ha,leH,inside⟩:=c.trajectory_common_interval hH margin
  obtain ⟨bound,room,small⟩:=inside a ha le_rfl
  have fx : picard ha (c.initialData hH) (c.timePrefix leH).spectrum=(c.timePrefix leH).spectrum := by
    rw [prefix_spectrum]
    exact prefix_fixed ha leH _ fixed
  refine ⟨a,ha,leH,bound,fx,?_⟩
  intro y hy fy
  exact (local_unique ha ((norm_nonneg _).trans margin.le) _ room small).unique ⟨hy,fy⟩ ⟨bound.le,fx⟩

/-- Equality of the actual smooth periodic angular fields on a common
positive time slab follows from their respective physical fixed-point laws. -/
theorem common_physical_angle {H J:ℝ} (hH:0<H) (hJ:0<J)
    (c:SmoothSlab H) (e:SmoothSlab J)
    (same:c.initialData hH=e.initialData hJ)
    (fc:picard hH (c.initialData hH) c.spectrum=c.spectrum)
    (fe:picard hJ (e.initialData hJ) e.spectrum=e.spectrum) :
    ∃a:ℝ,0<a ∧ ∃leH:a≤H, ∃leJ:a≤J,
      ∀t:Icc (0:ℝ) a,c.angle (prefixTime leH t)=e.angle (prefixTime leJ t) := by
  rw [←same] at fe
  obtain ⟨a,ha,ah,aj,eq⟩:=common_solution_prefix hH hJ (c.initialData hH) c.spectrum e.spectrum fc fe
  refine ⟨a,ha,ah,aj,?_⟩
  intro t
  have recon {B:ℝ} (g:SmoothSlab B) (leB:a≤B) :
      g.angle (prefixTime leB t)=AngularReality.reconstructedAngle (prefixSpectrum leB g.spectrum) t := by
    apply Field.angle_of_weighted_coeff
    · exact (g.smooth (prefixTime leB t)).continuous
    · exact g.periodic _
    · intro n;rfl
  rw [recon c ah,recon e aj,eq]

end PhysicalModes.SmoothSlab
end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.SmoothSlab.common_physical_angle

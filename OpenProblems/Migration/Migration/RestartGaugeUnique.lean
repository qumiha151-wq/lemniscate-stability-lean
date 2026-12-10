import Migration.RestartGaugeMatched
import Migration.RestartCommonSolution

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.NativeGauge
open PhysicalModes
namespace GaugedLaunch

/-- Two normalized smooth elastic launches with the same closed-slab initial
angle have equal smooth angular fields on a positive common prefix. At every
interior time the equality is pointwise for the real lifted tangent angles
of the immersions, evaluated in their respective native clocks. -/
theorem common_angle {H K:ℝ} {hH:0<H} {hK:0<K} {c:SmoothSlab H} {e:SmoothSlab K}
    (G:GaugedLaunch c hH) (E:GaugedLaunch e hK)
    (same:c.angle ⟨0,le_rfl,hH.le⟩=e.angle ⟨0,le_rfl,hK.le⟩) :
    ∃a:ℝ,0<a ∧ ∃ah:a≤H,∃ak:a≤K,
      (∀t:Icc (0:ℝ) a,c.angle (prefixTime ah t)=e.angle (prefixTime ak t)) ∧
      ∀t∈Ioo 0 a,∀s,G.θ (G.clock t) s=E.θ (E.clock t) s := by
  have data:c.initialData hH=e.initialData hK := by
    apply Subtype.ext
    funext n
    change (1+(n:ℝ)^2:ℝ) • coeff (c.angle ⟨0,le_rfl,hH.le⟩) n=
      (1+(n:ℝ)^2:ℝ) • coeff (e.angle ⟨0,le_rfl,hK.le⟩) n
    rw [same]
  obtain ⟨a,ha,ah,ak,eq⟩:=SmoothSlab.common_physical_angle hH hK c e data G.fixed E.fixed
  refine ⟨a,ha,ah,ak,eq,?_⟩
  intro t ht s
  have h₁:t∈Ioo 0 H:=⟨ht.1,ht.2.trans_le ah⟩
  have h₂:t∈Ioo 0 K:=⟨ht.1,ht.2.trans_le ak⟩
  let u:Icc (0:ℝ) a:=⟨t,ht.1.le,ht.2.le⟩
  have ext_eq:c.extend hH t=e.extend hK t := by
    unfold SmoothSlab.extend
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self h₁),projIcc_of_mem _ (Ioo_subset_Icc_self h₂)]
    have cl:prefixTime ah u=⟨t,Ioo_subset_Icc_self h₁⟩ := Subtype.ext rfl
    have el:prefixTime ak u=⟨t,Ioo_subset_Icc_self h₂⟩ := Subtype.ext rfl
    rw [←cl,←el]
    exact eq u
  apply Complex.ofReal_injective
  simpa only [G.values t h₁,E.values t h₂] using congrFun ext_eq s

end GaugedLaunch
end MigrationGeometry.RestartDuhamel.NativeGauge
#print axioms MigrationGeometry.RestartDuhamel.NativeGauge.GaugedLaunch.common_angle

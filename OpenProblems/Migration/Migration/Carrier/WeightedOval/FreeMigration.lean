import Migration.Carrier.WeightedOval.EmbeddedMigration
import Migration.Carrier.PrescribedTurn

/-! # Free elastic migration with prescribed signed turning and total initial length -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WeightedOval
open Gap Repeat Degree
variable {F : ℝ → ℝ → ℂ} {B L R T : ℝ} {n : ℤ}

/-- A regular evolution from an embedded initial curve keeps that property
for a nontrivial interval. The law can include a length penalty. -/
theorem early {P : (ℝ → ℂ) → ℝ → ℝ} (d : Evolution P T F) (h : Embedded (F 0)) :
    ∃ r∈Ioo 0 T, ∀ t∈Icc 0 r, Embedded (F t) := by
  have v : Embedded (F (clip T 0)) := by
    rwa [clip_eq (left_mem_Icc.mpr d.pos.le)]
  have w := d.slab.track.toTrack.embedded (t:=(0:ℝ)) v
  have p : ∀ᶠ t in 𝓝[≥] (0:ℝ), Embedded (F t) ∧ t<T := by
    filter_upwards [self_mem_nhdsWithin,w.filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds d.pos : ∀ᶠ t in 𝓝 (0:ℝ), t<T).filter_mono nhdsWithin_le_nhds]
      with t u a b
    rw [clip_eq (show t∈Icc 0 T from ⟨u,b.le⟩)] at a
    exact ⟨a,b⟩
  obtain ⟨r,j,k⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp p
  exact ⟨r,⟨j,(k (right_mem_Icc.mpr j.le)).2⟩,fun _ i => (k i).1⟩

/-- Increase the one-lap target before making repeated traversals.
The input length counts all traversals. -/
theorem prescribed (d : n≠0) (l : 0<L) (k : 0≤B) : FreeTarget n B L := by
  obtain ⟨_,_,_,s⟩ := exists_switch
  obtain ⟨_,_,_,_,a,v,w⟩ := s.crossing (B*|(n:ℝ)|)
  exact Degree.prescribe v d l k w a.le

/-- The orientation, total length and desired absolute separation are independent.
The simple loop persists for a positive initial interval. -/
theorem oriented (d : |n|=1) (l : 0<L) (R : ℝ) :
    ∃ T r F, Evolution freeSpeed T F ∧ r∈Ioo 0 T ∧
      (∀ t∈Icc 0 r, Embedded (F t)) ∧ (∀ t∈Icc 0 T, Turns (F t) n) ∧
      length (F 0)=L ∧ R < gap (-Complex.I) (F 0) (F T) ∧
      ∀ x, 0<(F 0 x).im ∧ (F T x).im < -max R 0 := by
  have a : n≠0 := fun e => by simp [e] at d
  obtain ⟨T,F,v,i,h,u,w,q⟩ := prescribed a l (by positivity : 0≤max R 0/L)
  obtain ⟨r,j,b⟩ := early v (h.mpr d)
  rw [div_mul_cancel₀ _ l.ne'] at w q
  exact ⟨T,r,F,v,j,b,i,u,(le_max_left ..).trans_lt w,fun x => ⟨(q x).1,(q x).2.1⟩⟩

end WeightedOval

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WeightedOval.early
#print axioms MigrationGeometry.Carrier.WeightedOval.prescribed
#print axioms MigrationGeometry.Carrier.WeightedOval.oriented

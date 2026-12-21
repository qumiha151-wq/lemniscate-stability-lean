import Migration.Carrier.GroundEvolution

/-! # Families of regular periodic arcs with nonvanishing chords up to a fixed range -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Chord
variable {E : Type} [TopologicalSpace E] {Y Z : E → ℝ → ℂ} {D : ℝ}
  {s t r h : ℝ} {i : E}

structure Family (Y Z : E → ℝ → ℂ) (D : ℝ) : Prop where
  pos : 0 < D
  cy : Continuous (Function.uncurry Y)
  cz : Continuous (Function.uncurry Z)
  dy : ∀ i s, HasDerivAt (Y i) (Z i s) s
  reg : ∀ i s, Z i s ≠ 0
  period : ∀ i, Function.Periodic (Z i) (2*π)
  chord_period : ∀ i h, Function.Periodic (fun s => Y i (s+h) - Y i s) (2*π)
  short : ∀ i s, ∀ h ∈ Ioc 0 D, Y i (s+h) ≠ Y i s

variable [CompactSpace E]

theorem Family.modulus (u : Family Y Z D) {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i s, ∀ h ∈ Icc 0 δ, ‖Z i (s+h) - Z i s‖ < ε := by
  have c : Continuous (fun z : ℝ × E × ℝ => ‖Z z.2.1 (z.2.2+z.1) - Z z.2.1 z.2.2‖) :=
    ((u.cz.comp (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_fst))).sub
      (u.cz.comp continuous_snd)).norm
  have a : ∀ᶠ h in 𝓝 (0:ℝ), ∀ z ∈ (univ : Set E) ×ˢ cell,
      ‖Z z.1 (z.2+h) - Z z.1 z.2‖ < ε := by
    apply slice (isCompact_univ.prod cell_compact)
    intro v _
    exact c.continuousAt.eventually (gt_mem_nhds (by simpa using p))
  obtain ⟨δ,d,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp a
  refine ⟨δ,d,fun i s h r => ?_⟩
  have j : Function.Periodic (fun x => Z i (x+h) - Z i x) (2*π) := by
    intro x
    simp only [add_right_comm x (2*π) h,u.period i x,u.period i (x+h)]
  obtain ⟨t,v,e⟩ := j.exists_mem_Ico period_pos s 0
  rw [zero_add] at v
  rw [show Z i (s+h) - Z i s = Z i (t+h)-Z i t from e]
  exact b (show h ∈ Metric.closedBall (0:ℝ) δ by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg r.1]; exact r.2)
    (i,t) ⟨mem_univ _,Ico_subset_Icc_self v⟩

variable [Nonempty E]

theorem Family.minimum_speed (u : Family Y Z D) :
    ∃ z : ℝ, 0 < z ∧ ∀ i s, z ≤ ‖Z i s‖ := by
  obtain ⟨v,_,k⟩ := (isCompact_univ.prod cell_compact).exists_isMinOn
    ⟨(Classical.arbitrary E,0),mem_univ _,left_mem⟩ u.cz.norm.continuousOn
  refine ⟨‖Z v.1 v.2‖,norm_pos_iff.mpr (u.reg _ _),fun i s => ?_⟩
  obtain ⟨t,r,e⟩ := (u.period i).exists_mem_Ico period_pos s 0
  rw [zero_add] at r
  rw [e]
  exact k (show (i,t) ∈ univ ×ˢ cell from ⟨mem_univ _,Ico_subset_Icc_self r⟩)

end Chord

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Chord.Family.modulus
#print axioms MigrationGeometry.Carrier.Chord.Family.minimum_speed

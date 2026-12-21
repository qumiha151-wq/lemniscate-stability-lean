import Migration.Carrier.SharpBarrier

/-! # A single angular cap traps the entire subsequent orbit -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable {U : ℝ → Slice} {D P t : ℝ}

structure Path (U : ℝ → Slice) (P : ℝ) : Prop where
  horizontal : ∀ t ≥ 0, (U t).Horizontal
  fixed : ∀ t ≥ 0, (U t).advance = P
  cont : ContinuousOn (fun t => (U t).span) (Ici 0)
  bound : ∀ t ≥ 0, (U t).energy ≤ (U 0).energy

structure Inside (U : ℝ → Slice) (P : ℝ) : Prop where
  narrow : (U 0).span < π
  below : (U 0).energy * P < barrier π

theorem Path.pos (h : Path U P) : 0 < P := (h.horizontal 0 le_rfl).pos.trans_eq (h.fixed 0 le_rfl)

theorem Path.no_crossing (h : Path U P) (a : Inside U P) (t : ℝ) (r : 0 ≤ t) :
    (U t).span < π := by
  by_contra! n
  obtain ⟨s,k,j⟩ := intermediate_value_Icc r
    (h.cont.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)) ⟨a.narrow.le,n⟩
  change (U s).span = π at j
  have b := (U s).barrier_bound (h.horizontal s k.1) j.le
  rw [j,h.fixed s k.1] at b
  exact a.below.not_ge (b.trans (mul_le_mul_of_nonneg_right (h.bound s k.1) h.pos.le))

theorem Path.trapped (h : Path U P) (a : Inside U P) :
    ∃ D ∈ Ico 0 π, barrier D = (U 0).energy * P ∧
      ∀ t ≥ 0, (U t).span ≤ D ∧ (U t).len ≤ P / cos (D/2) := by
  have b : (U 0).energy * P ∈ Icc (barrier 0) (barrier π) := by
    rw [barrier_zero]; exact ⟨mul_nonneg (U 0).energy_nn h.pos.le,a.below.le⟩
  obtain ⟨D,u,y⟩ := intermediate_value_Icc pi_pos.le barrier_cont.continuousOn b
  have l : D < π := u.2.lt_of_ne fun k => a.below.ne (y.symm.trans (congrArg barrier k))
  refine ⟨D,⟨u.1,l⟩,y,fun t r => ?_⟩
  have n := h.no_crossing a t r
  have j := (U t).barrier_bound (h.horizontal t r) n.le
  rw [h.fixed t r] at j
  have k : (U t).span ≤ D := by
    by_contra! e
    exact (barrier_strict u ⟨(U t).span_nn,n.le⟩ e).not_ge
      (j.trans ((mul_le_mul_of_nonneg_right (h.bound t r) h.pos.le).trans_eq y.symm))
  refine ⟨k,?_⟩
  have z : 0 < cos (D/2) := cos_pos_of_mem_Ioo ⟨by linarith [u.1,pi_pos],by linarith⟩
  have c : cos (D/2) ≤ (U t).margin := cos_le_cos_of_nonneg_of_le_pi
    (div_nonneg (U t).span_nn two_pos.le) (by linarith [pi_pos]) (by linarith)
  rw [le_div_iff₀ z,mul_comm]
  exact (mul_le_mul_of_nonneg_right c (U t).len_pos.le).trans
    (((U t).length_control (h.horizontal t r) n.le).trans_eq (h.fixed t r))

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.Path.trapped

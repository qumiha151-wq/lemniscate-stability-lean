import PenalizedMigration.Carrier.FreePersistence

/-! # A common strict crossing persists for all early starts and all sufficiently late observations -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Gap MaterialGauge
variable {J : Set ℝ} {D : Flow.SmoothPeriodicImmersion J} {a b t T γ : ℝ}
    {q : ℝ → ℝ} {F : ℝ → ℝ → ℂ}
open Repeat
variable {v : ℂ} {B r δ Γ : ℝ}

theorem late_window (s : Slab T F) (w : Window v r B δ (F a) (F T)) (u : a ∈ Ioo 0 T) :
    ∀ᶠ b in 𝓝[<] T, b ∈ Ioo 0 T ∧ a < b ∧ Window v r B δ (F a) (F b) := by
  have d : Window v r B δ (F a) (F (clip T T)) := by
    rwa [clip_eq (right_mem_Icc.mpr s.pos.le)]
  have g := Window.open_end (G:=fun y => F (clip T y)) (t:=T) d
    (clip_cont s.pos s.reg.continuousOn)
  filter_upwards [self_mem_nhdsWithin,g.filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds u.2 : ∀ᶠ b in 𝓝 T, a < b).filter_mono nhdsWithin_le_nhds] with b i j k
  have q : b ∈ Ioo 0 T := ⟨u.1.trans k,i⟩
  rw [clip_eq (Ioo_subset_Icc_self q)] at j
  exact ⟨q,k,j⟩

theorem local_interval (p : Evolution freeSpeed T F) (u : a ∈ Ioo 0 T) (i : b ∈ Ioo 0 T)
    (j : a < b) (d : 0 < δ) (w : Window v r B δ (F a) (F b)) :
    Penalty.Local (b-a) v r B (δ/2) (F a) := by
  have k := (stable_interval p u i j).terminal (sub_pos.mpr j)
  simp only [shifted,add_zero,add_sub_cancel] at k
  exact Penalty.persist w d k

theorem early_late (p : Evolution freeSpeed T F) (w : Window v r B δ (F 0) (F T))
    (d : 0 < δ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Restart F T v r B δ ε a ∧
      ∀ᶠ b in 𝓝[<] T, b ∈ Ioo a T ∧ Penalty.Local (b-a) v r B (δ/2) (F a) := by
  filter_upwards [p.slab.later w e] with a k
  refine ⟨k,?_⟩
  filter_upwards [late_window p.slab k.event k.time] with b h
  exact ⟨⟨h.2.1,h.1.2⟩,local_interval p k.time h.1 h.2.1 d h.2.2⟩

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.local_interval
#print axioms MigrationGeometry.Carrier.Winding.early_late

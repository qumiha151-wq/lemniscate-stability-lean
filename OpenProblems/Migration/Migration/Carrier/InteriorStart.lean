import Migration.Carrier.TimeSlab

/-! # Restart at a smooth positive time without moving the terminal observation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {F : ℝ → ℝ → ℂ} {R s : ℝ}

structure Restart (F : ℝ → ℝ → ℂ) (R : ℝ) (v : ℂ) (r B a ε s : ℝ) : Prop where
  time : s ∈ Ioo 0 R
  early : s < ε
  smooth : ContDiff ℝ ∞ (F s)
  event : Window v r B a (F s) (F R)
  length : |Repeat.length (F s)-Repeat.length (F 0)| < ε
  energy : |Repeat.energy (F s)-Repeat.energy (F 0)| < ε

theorem Slab.later (h : Slab R F) (w : Window v r B a (F 0) (F R))
    {ε : ℝ} (p : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), Restart F R v r B a ε s := by
  have j : Window v r B a (F (clip R 0)) (F R) := by
    rw [clip_eq (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,h.pos.le⟩)]
    exact w
  have b := Window.restart (F := fun t => F (clip R t)) (t := (0:ℝ)) j h.track p
  filter_upwards [self_mem_nhdsWithin,b.filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds h.pos : ∀ᶠ s in 𝓝 (0:ℝ), s < R).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds p : ∀ᶠ s in 𝓝 (0:ℝ), s < ε).filter_mono nhdsWithin_le_nhds] with s i k l e
  have t : s ∈ Ioo 0 R := ⟨i,l⟩
  rw [clip_eq (Ioo_subset_Icc_self t),clip_eq (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,h.pos.le⟩)] at k
  exact ⟨t,e,h.smooth s t,k.1,k.2.1,k.2.2⟩

theorem Slab.choose (h : Slab R F) (w : Window v r B a (F 0) (F R))
    {ε : ℝ} (p : 0 < ε) : ∃ s, Restart F R v r B a ε s := (h.later w p).exists

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Slab.later
#print axioms MigrationGeometry.Carrier.Gap.Slab.choose

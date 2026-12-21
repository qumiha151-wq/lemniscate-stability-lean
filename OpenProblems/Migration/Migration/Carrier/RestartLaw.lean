import Migration.Carrier.NormalMotion

/-! # The shifted motion has the same normal law through the original terminal time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R : ℝ}
variable {F : ℝ → ℝ → ℂ} {P Q : (ℝ → ℂ) → ℝ → ℝ}

theorem Slab.drop (h : Slab R F) (d : NormalLaw P R F)
    (m : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioc 0 R ×ˢ (univ : Set ℝ)))
    {s : ℝ} (u : s ∈ Ioo 0 R) : Evolution P (R-s) (shifted s F) := by
  have i {t : ℝ} (e : t ∈ Icc 0 (R-s)) : s+t ∈ Ioc 0 R :=
    ⟨add_pos_of_pos_of_nonneg u.1 e.1,by linarith [e.2]⟩
  refine ⟨sub_pos.mpr u.2,?_,fun _ t => h.per _ (Ioc_subset_Icc_self (i t)),
    fun _ t => h.speed _ (Ioc_subset_Icc_self (i t)),d.drop u.1.le⟩
  exact m.comp ((contDiffOn_const.add contDiffOn_fst).prodMk contDiffOn_snd)
    (fun _ t => ⟨i t.1,mem_univ _⟩)

theorem Evolution.drop (h : Evolution P R F) {s : ℝ} (u : s ∈ Ioo 0 R) :
    Evolution P (R-s) (shifted s F) :=
  h.slab.drop h.law (h.smooth.mono (prod_mono Ioc_subset_Icc_self (Subset.refl _))) u

theorem Restart.evolution {ε s : ℝ} (j : Restart F R v r B a ε s) (h : Slab R F)
    (d : NormalLaw P R F)
    (m : ContDiffOn ℝ ∞ (Function.uncurry F) (Ioc 0 R ×ˢ (univ : Set ℝ))) :
    Evolution P (R-s) (shifted s F) ∧
      Window v r B a (shifted s F 0) (shifted s F (R-s)) := by
  refine ⟨h.drop d m j.time,?_⟩
  rw [shifted,shifted,add_zero,add_sub_cancel]
  exact j.event

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Restart.evolution
#print axioms MigrationGeometry.Carrier.Gap.Evolution.drop

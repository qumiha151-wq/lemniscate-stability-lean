import Migration.Carrier.NormalInteraction

/-! # Joint smoothness in the background and the six entries of the test -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}


theorem mix_smooth {a : E → Fields} {s : E → Slots}
    (d : ContDiffAt ℝ ∞ a y) (h : ContDiffAt ℝ ∞ s y) :
    ContDiffAt ℝ ∞ (fun p => mix (a p) (s p)) y := by
  have j := d.fst
  have b := d.snd.fst
  have c := d.snd.snd.fst
  have i := h.snd.fst
  have l := h.snd.snd.fst
  have m := h.snd.snd.snd.fst
  have n := h.snd.snd.snd.snd.fst
  have v := h.fst.fst
  have u := h.fst.snd.fst
  have w := h.fst.snd.snd.fst
  have two := contDiffAt_const (x := y) (n := ∞) (𝕜 := ℝ) (c := (2:ℂ))
  have three := contDiffAt_const (x := y) (n := ∞) (𝕜 := ℝ) (c := (3:ℂ))
  refine (j.mul i).prodMk (((j.mul (v.add l)).add (b.mul i)).prodMk
    (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)))
  · exact ((j.mul ((two.mul u).add m)).add (b.mul (v.add (two.mul l)))).add (c.mul i)
  · exact (((j.mul ((three.mul w).add n)).add (b.mul ((three.mul u).add
      (three.mul m)))).add (c.mul (v.add (three.mul l)))).add (d.snd.snd.snd.fst.mul i)
  · exact d.snd.snd.snd.snd.mul h.snd.snd.snd.snd.snd

theorem main_smooth {a : E → ℂ} {s : E → Slots}
    (d : ContDiffAt ℝ ∞ a y) (h : ContDiffAt ℝ ∞ s y) :
    ContDiffAt ℝ ∞ (fun p => main (a p) (s p)) y :=
  (d.mul h.fst.fst).prodMk ((d.mul h.fst.snd.fst).prodMk ((d.mul h.fst.snd.snd.fst).prodMk
    ((d.mul h.fst.snd.snd.snd.fst).prodMk (d.mul h.fst.snd.snd.snd.snd))))

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.mix_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.main_smooth

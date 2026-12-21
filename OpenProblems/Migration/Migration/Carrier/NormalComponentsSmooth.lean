import Migration.Carrier.NormalComponents

/-! # Joint smoothness of the moving normal coordinates in one cell -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical

theorem pair_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f g : E → ℝ} (s : ContDiffAt ℝ ∞ f x) (t : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => pair (f y) (g y)) x :=
  (castC s).add (contDiffAt_const.mul (castC t))

theorem components_smooth (y : ℝ × RealJet) :
    ContDiffAt ℝ ∞ (Function.uncurry components) y := by
  have x : ContDiffAt ℝ ∞ Prod.fst y := contDiffAt_fst
  have q : ContDiffAt ℝ ∞ Prod.snd y := contDiffAt_snd
  have i := k_smooth.contDiffAt.comp y x
  have j := p_smooth.contDiffAt.comp y x
  have v := q.fst
  have a := q.snd.fst
  have b := q.snd.snd.fst
  have c := q.snd.snd.snd.fst
  have d := q.snd.snd.snd.snd.fst
  have w := q.snd.snd.snd.snd.snd
  have l := (i.pow 3).neg.div_const (2:ℝ)
  have m := (((contDiffAt_const (c := (3:ℝ))).mul (i.pow 2)).mul j).neg.div_const (2:ℝ)
  have n : ContDiffAt ℝ ∞ (fun u : ℝ × RealJet => N u.1) y :=
    contDiffAt_const.mul (T_smooth.contDiffAt.comp y x)
  have r := pair_smooth (i.mul v).neg a
  have s := pair_smooth ((j.mul v).add (i.mul a)).neg b
  have t := pair_smooth (((l.mul v).add (((contDiffAt_const (c := (2:ℝ))).mul j).mul a)).add
    (i.mul b)).neg c
  have three := contDiffAt_const (𝕜 := ℝ) (n := ∞) (x := y) (c := (3:ℝ))
  have o := pair_smooth ((((m.mul v).add ((three.mul l).mul a)).add
    ((three.mul j).mul b)).add (i.mul c)).neg d
  exact (r.prodMk (s.prodMk (t.prodMk (o.prodMk (n.mul (castC w)))))).prodMk
    ((contDiffAt_const.mul (castC v)).prodMk ((contDiffAt_const.mul (castC a)).prodMk
      ((contDiffAt_const.mul (castC b)).prodMk ((contDiffAt_const.mul (castC c)).prodMk
      (n.mul (castC v))))))

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.pair_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.components_smooth

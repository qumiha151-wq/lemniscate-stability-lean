import Migration.Carrier.LiftSplit

/-! # The remaining higher derivatives enter through one smooth periodic matrix -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Horizontal

theorem high_smooth (p : ℝ × High) : ContDiffAt ℝ ∞ (Function.uncurry high) p := by
  have g : ContDiffAt ℝ ∞ Prod.fst p := contDiffAt_fst
  have q : ContDiffAt ℝ ∞ Prod.snd p := contDiffAt_snd
  have s := shape_smooth.contDiffAt.comp p g
  have i := (smooth_deriv shape_smooth).contDiffAt.comp p g
  have j := (smooth_deriv (smooth_deriv shape_smooth)).contDiffAt.comp p g
  have m := (drive_smooth shape_smooth).contDiffAt.comp p g
  have a := q.fst
  have b := q.snd.fst
  have c := q.snd.snd.fst
  have l := q.snd.snd.snd
  have P₀ := (P_smooth.contDiffAt.comp p g).div_const (drift:ℂ)
  have Q₀ := (Q_smooth.contDiffAt.comp p g).div_const (drift:ℂ)
  refine ((s.mul a).div_const _).prodMk
    ((((i.mul a).add (s.mul b)).div_const _).prodMk (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)))
  · exact (a.add (((j.mul a).add ((contDiffAt_const.mul i).mul b)).add (s.mul c))).div_const _
  · exact (b.add ((((m.mul a).add ((contDiffAt_const.mul j).mul b)).add
      ((contDiffAt_const.mul i).mul c)).add (s.mul l.fst))).div_const _
  · exact (P₀.mul l.snd.fst).sub (Q₀.mul l.snd.snd)

def matrix (x : ℝ) := fderiv ℝ (high x) 0

theorem matrix_apply (x : ℝ) (q : High) : matrix x q = high x q := by
  apply section_linear (f := high) (p := x) (high_smooth _)
  intro s a
  simp only [high,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem matrix_smooth : ContDiff ℝ ∞ matrix :=
  contDiff_iff_contDiffAt.mpr fun _ => differential_smooth (high_smooth _)

theorem matrix_period : Function.Periodic matrix (2*π) := by
  intro x
  apply ContinuousLinearMap.ext
  intro q
  simp only [matrix_apply,high,drive,shape_period x,P_period x,Q_period x,
    derivative_period shape_period x,derivative_period (derivative_period shape_period) x,
    derivative_period (derivative_period (derivative_period shape_period)) x]

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.high_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.matrix_apply
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.matrix_smooth
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.matrix_period

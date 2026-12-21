import Migration.Carrier.SmoothPartials

/-! # Obtain all the smooth jet entries directly from a jointly smooth slow position -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}

variable {Y : ℝ → ℝ → ℂ} {r : E → ℝ × ℝ} {e x : E → ℝ}

def state (Y : ℝ → ℝ → ℂ) (e x : ℝ) (p : ℝ × ℝ) : Scale :=
  scheme e (da Y p.1) (da (da Y) p.1) (da (da (da Y)) p.1)
    x p.2 (dt (da Y) p.1 p.2) (dt (da (da Y)) p.1 p.2)

theorem phase_smooth {z a : E → ℂ} (l : ContDiffAt ℝ ∞ z y) (m : ContDiffAt ℝ ∞ a y)
    (u : z y ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => phaseRate (z w) (a w)) y :=
  divC (bar m) (l.mul ((bar l).pow 3))
    (mul_ne_zero u (pow_ne_zero 3 (by simpa using u)))

theorem state_smooth (d : ContDiffAt ℝ ∞ (Function.uncurry Y) (r y))
    (u : da Y (r y).1 (r y).2 ≠ 0) (j : ContDiffAt ℝ ∞ r y)
    (l : ContDiffAt ℝ ∞ e y) (m : ContDiffAt ℝ ∞ x y) :
    Scale.Smooth (fun w => state Y (e w) (x w) (r w)) y := by
  have z := da_smooth d
  have a := da_smooth z
  have b := da_smooth a
  have c := da_smooth b
  have f := da_smooth c
  have h := da_smooth f
  have e₁ := castC l
  have g := shape_smooth.contDiffAt.comp y m
  have g₁ := (smooth_deriv shape_smooth).contDiffAt.comp y m
  have g₂ := (smooth_deriv (smooth_deriv shape_smooth)).contDiffAt.comp y m
  have g₃ := (smooth_deriv (smooth_deriv (smooth_deriv shape_smooth))).contDiffAt.comp y m
  have z' := z.comp (f := r) y j
  have a' := a.comp (f := r) y j
  have b' := b.comp (f := r) y j
  have c' := c.comp (f := r) y j
  have f' := f.comp (f := r) y j
  have h' := h.comp (f := r) y j
  have zt := (dt_smooth z).comp (f := r) y j
  have at' := (dt_smooth a).comp (f := r) y j
  refine ⟨z',a',g.mul (b'),?_,?_,?_,?_,?_⟩
  · exact (g₁.mul (b')).add ((e₁.mul g).mul (c'))
  · exact (b').add (((g₂.mul (b')).add
      (((contDiffAt_const.mul e₁).mul g₁).mul (c'))).add
      (((e₁.pow 2).mul g).mul (f')))
  · exact (e₁.mul (c')).add ((((g₃.mul (b')).add
      (((contDiffAt_const.mul e₁).mul g₂).mul (c'))).add
      (((contDiffAt_const.mul (e₁.pow 2)).mul g₁).mul (f'))).add
      (((e₁.pow 3).mul g).mul (h')))
  · exact contDiffAt_const.mul (phase_smooth (z') (a') u)
  · exact contDiffAt_const.mul (((P_smooth.contDiffAt.comp y m).mul
      (zt)).sub ((e₁.mul (Q_smooth.contDiffAt.comp y m)).mul
      (at')))

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.phase_smooth
#print axioms MigrationGeometry.Carrier.Modulation.state_smooth

import Migration.Carrier.CellInverse

/-! # Regularity gain of four derivatives with no loss at the inflections -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}


theorem regular {n : ℕ} (c : ContDiff ℝ n V.J) : ContDiff ℝ n V.r := by
  induction n with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using V.cr
  | succ n ih =>
    have d := ih (c.of_le (by exact_mod_cast Nat.le_succ n))
    have a := smooth_step V.dz d
    have b := smooth_step V.dw a
    have u := smooth_step V.du b
    have v := smooth_step V.dv u
    have e : V.r = fun s => V.J s - 5/2*((k s)^2 * V.w s + 2*k s*p s*V.u s) -
        (3*(p s)^2 - (k s)^4/2)*V.v s := by
      funext s; unfold J; ring
    obtain ⟨r,t⟩ := waves_smooth (n+1)
    rw [e]
    exact (c.sub (contDiff_const.mul (((r.pow 2).mul (b.of_le (by gcongr; omega))).add
      (((contDiff_const.mul r).mul t).mul (u.of_le (by gcongr; omega)))))).sub
        (((contDiff_const.mul (t.pow 2)).sub ((r.pow 4).div_const _)).mul
          (v.of_le (by gcongr; omega)))

theorem gain {n : ℕ} (c : ContDiff ℝ n V.J) :
    ContDiff ℝ ((n+4:ℕ) : ℕ∞ω) V.v :=
  smooth_step V.dv (smooth_step V.du (smooth_step V.dw (smooth_step V.dz (V.regular c))))

theorem smooth (c : ContDiff ℝ ∞ V.J) : ContDiff ℝ ∞ V.v := by
  apply contDiff_infty.mpr
  intro n
  exact (V.gain (contDiff_infty.mp c n)).of_le (by gcongr; omega)

end Jet

theorem inverse_smooth {f : ℝ → ℝ} (c : ContDiff ℝ ∞ f)
    (q : Function.Periodic f (2*π)) (z : Balanced f) :
    ContDiff ℝ ∞ (inverse f) := by
  obtain ⟨V,v,_,_,rfl⟩ := inverse_solves c.continuous q z
  rw [← v]
  exact V.smooth c

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.gain
#print axioms MigrationGeometry.Carrier.inverse_smooth

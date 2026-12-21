import Migration.Carrier.NormalAmplitude

/-! # The actual derivative tuple agrees with the scaled slow data on the diagonal -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Vertical
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable {τ t x : ℝ} {n : ℕ}

def changes (Z : ℝ → ℝ → ℂ) (τ x : ℝ) : Fields :=
  (da Z τ x,da (da Z) τ x,da (da (da Z)) τ x,da (da (da (da Z))) τ x,dt Z τ x)

theorem changes_eq (d : RegularOn Y J) (h : slowTime e τ ∈ J) (x : ℝ) :
    changes (amplitude Y e) τ x = e • shifts Y (e,x,slowTime e τ,e*x) := by
  let Z := da Y (slowTime e τ)
  have s : ContDiff ℝ ∞ Z := smooth_slice fun a => da_smooth (d.smooth _ h a)
  have v : amplitude Y e τ = stretch Z e := rfl
  have j : dt (amplitude Y e) τ x =
      (e:ℂ)*(shifts Y (e,x,slowTime e τ,e*x)).2.2.2.2 := (amplitude_time d h x).deriv
  change (deriv (amplitude Y e τ) x,deriv (deriv (amplitude Y e τ)) x,
    Horizontal.drive (amplitude Y e τ) x,deriv (Horizontal.drive (amplitude Y e τ)) x,
    dt (amplitude Y e) τ x) = _
  rw [v,stretch_four s,stretch_three s,stretch_two s,stretch_one s,j]
  simp only [shifts,da,Horizontal.drive,Z,Prod.smul_mk,Complex.real_smul,Prod.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring,trivial⟩

theorem shifts_smooth (d : RegularOn Y J) {q : CellPoint} (h : q.2.2.1 ∈ J) :
    ContDiffAt ℝ ∞ (shifts Y) q := by
  have j : ContDiffAt ℝ ∞ (fun u : CellPoint => u.2.2) q := contDiffAt_snd.snd
  have s := castC (contDiffAt_fst (p := q) (𝕜 := ℝ) (n := ∞))
  have z := da_smooth (d.smooth _ h q.2.2.2)
  have a := da_smooth z
  have b := da_smooth a
  have c := da_smooth b
  have k {f : ℝ → ℝ → ℂ} (w : ContDiffAt ℝ ∞ (Function.uncurry f) q.2.2) :
      ContDiffAt ℝ ∞ (fun u : CellPoint => f u.2.2.1 u.2.2.2) q :=
    w.comp (f := fun u : CellPoint => u.2.2) q j
  exact (k a).prodMk ((s.mul (k b)).prodMk (((s.pow 2).mul (k c)).prodMk
    (((s.pow 3).mul (k (da_smooth c))).prodMk ((contDiffAt_const.mul s).mul (k (dt_smooth z))))))

end Vertical

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Vertical.changes_eq
#print axioms MigrationGeometry.Carrier.Modulation.Vertical.shifts_smooth

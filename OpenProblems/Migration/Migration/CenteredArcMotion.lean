import Migration.NormalJacobiEnergy

/-! An exact averaging identity at a material label in centered arclength. -/
noncomputable section
open MeasureTheory
namespace MigrationGeometry.MaterialMotion

theorem flank_identity (r : ℝ) (f v q : ℝ → ℝ)
    (hf : ∀ s, HasDerivAt f (v s) s) (hv : ∀ s, HasDerivAt v (q s) s)
    (hq : Continuous q) :
    (∫ s in (0:ℝ)..r, f s) - r*f 0 - r^2/2*v 0 =
      ∫ s in (0:ℝ)..r, (s-r)^2/2*q s := by
  let weight := fun s : ℝ => (s-r)^2/2
  let flux := fun s : ℝ => (s-r)*f s - weight s*v s
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have cq : Continuous (fun s => weight s * q s) := by dsimp [weight]; fun_prop
  have d (s : ℝ) : HasDerivAt flux (f s-weight s*q s) s := by
    have x := (hasDerivAt_id s).sub_const r
    have h := (x.mul (hf s)).sub (((x.pow 2).div_const 2).mul (hv s))
    apply h.congr_deriv
    dsimp [weight]
    ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=r) (fun s _ => d s)
    ((cf.sub cq).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable ..) (cq.intervalIntegrable ..)] at ft
  dsimp [flux,weight] at ft ⊢
  linarith [ft]

theorem flank_squared_weight (r : ℝ) :
    (∫ s in (0:ℝ)..r, ((s-r)^2/2)^2) = r^5/20 := by
  have d (s : ℝ) : HasDerivAt (fun x => (x-r)^5/20) (((s-r)^2/2)^2) s := by
    have h := (((hasDerivAt_id s).sub_const r).pow 5).div_const 20
    apply h.congr_deriv
    dsimp
    ring
  have c : Continuous (fun s : ℝ => ((s-r)^2/2)^2) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=r)
    (fun s _ => d s) (c.intervalIntegrable ..)
  rw [h]
  ring

#print axioms flank_identity
#print axioms flank_squared_weight
end MigrationGeometry.MaterialMotion


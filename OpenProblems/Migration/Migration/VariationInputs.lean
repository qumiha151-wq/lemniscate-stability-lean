import Migration.VariationCurry
import Migration.VariationExtract
import Migration.VariationTranslate

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

/-- Differentiating along the spatial direction on a parameter plane. -/
theorem smooth_family_jet {f : ℝ → ℝ → ℝ} (sm : ContDiff ℝ ∞ (Function.uncurry f))
    (j : ℕ) : ContDiff ℝ ∞ (fun z : ℝ×ℝ => iteratedDeriv j (f z.1) z.2) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]; exact sm
  | succ j ih =>
    let g := fun z : ℝ×ℝ => iteratedDeriv j (f z.1) z.2
    have h : ContDiff ℝ ∞ (fun z => fderiv ℝ g z ((0,1):ℝ×ℝ)) :=
      (ih.fderiv_right (by simp)).clm_apply contDiff_const
    convert h using 1
    funext z
    rcases z with ⟨s,x⟩
    have d := ((ih.differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))).deriv
    rw [iteratedDeriv_succ]
    exact d

/-- Smooth parameter and translation dependence in the weighted data
space. Extract from f + f'''' to use just one bounded linear operator. -/
theorem shifted_initial_smooth {f : ℝ → ℝ → ℝ}
    (sm : ContDiff ℝ ∞ (Function.uncurry f))
    (per : ∀ s, Function.Periodic (f s) period) (sf : ∀ s, ContDiff ℝ ∞ (f s)) :
    ContDiff ℝ ∞ (fun z : ℝ×ℝ => shiftData z.2 (realData (f z.1) (per z.1) (sf z.1))) := by
  let g (z : ℝ×ℝ) (x : ℝ) := f z.1 (x+z.2)
  let M (z : (ℝ×ℝ)×ℝ) := (z.1.1,z.2 + z.1.2)
  have cm : ContDiff ℝ ∞ M := (contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_snd.add (contDiff_snd.comp contDiff_fst))
  let G := fun z : (ℝ×ℝ)×ℝ => f z.1.1 (z.2+z.1.2)+iteratedDeriv 4 (f z.1.1) (z.2+z.1.2)
  have cg : ContDiff ℝ ∞ G := (sm.comp cm).add ((smooth_family_jet sm 4).comp cm)
  let W (z : ℝ×ℝ) : C(Icc (0:ℝ) period, ℝ) :=
    ⟨fun x => G (z,x),cg.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have h := smooth_on_compact_parameter cg W (fun _ _ => rfl)
  convert (extractData.contDiff.comp h) using 1
  funext z
  symm
  rw [Function.comp_apply]
  have pg : Function.Periodic (g z) period := fun x => by
    unfold g
    rw [add_right_comm,per z.1]
  have sg : ContDiff ℝ ∞ (g z) := (sf z.1).comp (contDiff_id.add contDiff_const)
  rw [realData_shift (per z.1) (sf z.1) pg sg z.2 (fun x => rfl)]
  apply extractData_eq
  intro x
  change _ = _ + iteratedDeriv 4 (fun y => f z.1 (y+z.2)) x
  rw [iteratedDeriv_comp_add_const]
  rfl

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.smooth_family_jet
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.shifted_initial_smooth

import Migration.Carrier.SmoothCoefficient

/-! # Spatial and temporal derivatives of a joint smooth family, including at slab endpoints -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {Y : ℝ → ℝ → ℂ} {t a : ℝ}

def da (Y : ℝ → ℝ → ℂ) (t : ℝ) := deriv (Y t)

def dt (Y : ℝ → ℝ → ℂ) (t a : ℝ) := deriv (fun s => Y s a) t

theorem da_smooth (d : ContDiffAt ℝ ∞ (Function.uncurry Y) (t,a)) :
    ContDiffAt ℝ ∞ (Function.uncurry (da Y)) (t,a) := by
  have l : ContDiffAt ℝ ∞ (Function.uncurry (fun w : ℝ × ℝ => Y w.1)) ((t,a),a) :=
    d.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) ((t,a),a) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have j := l.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)
  exact j.clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem dt_smooth (d : ContDiffAt ℝ ∞ (Function.uncurry Y) (t,a)) :
    ContDiffAt ℝ ∞ (Function.uncurry (dt Y)) (t,a) := by
  have l : ContDiffAt ℝ ∞ (Function.uncurry (fun w : ℝ × ℝ => fun s => Y s w.2)) ((t,a),t) :=
    d.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.2,p.1.2)) ((t,a),t) (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  have j := l.fderiv (g := Prod.fst) (m := ∞) contDiffAt_fst (by simp)
  exact j.clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem smooth_slice (d : ∀ a, ContDiffAt ℝ ∞ (Function.uncurry Y) (t,a)) :
    ContDiff ℝ ∞ (Y t) := by
  rw [contDiff_iff_contDiffAt]
  exact fun a => (d a).comp _ (contDiffAt_const.prodMk contDiffAt_id)

theorem time_slice (d : ContDiffAt ℝ ∞ (Function.uncurry Y) (t,a)) :
    HasDerivAt (fun s => Y s a) (dt Y t a) t := by
  have m : ContDiffAt ℝ ∞ (fun s => Y s a) t :=
    d.comp (f := fun s => (s,a)) t (contDiffAt_id.prodMk contDiffAt_const)
  exact (m.differentiableAt (by simp)).hasDerivAt

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.da_smooth
#print axioms MigrationGeometry.Carrier.Modulation.dt_smooth
#print axioms MigrationGeometry.Carrier.Modulation.smooth_slice
#print axioms MigrationGeometry.Carrier.Modulation.time_slice

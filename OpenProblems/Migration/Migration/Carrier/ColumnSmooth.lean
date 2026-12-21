import Migration.Carrier.ColumnBalance

/-! # Smoothness of the second order coefficient in the sensitive first column -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e x : E → ℝ} {K : Set E}
variable {D : E → Scale}
namespace Scale

def restZ (x e : ℝ) (D : Scale) := fun q => (D.shift q).remainder e x
def jacZ (x e : ℝ) (D : Scale) := fderiv ℝ (restZ x e D) 0

variable {y : E}

theorem Smooth.shifted (d : Smooth D y) :
    Smooth (fun p : E × ℂ => (D p.1).shift p.2) (y,0) := by
  have l : ContDiffAt ℝ ∞ Prod.fst (y,(0:ℂ)) := contDiffAt_fst
  have i {a : E → ℂ} (m : ContDiffAt ℝ ∞ a y) :
      ContDiffAt ℝ ∞ (fun p : E × ℂ => a p.1) (y,0) := m.comp _ l
  exact ⟨(i d.z).add contDiffAt_snd,i d.a,i d.f,i d.g,i d.b,i d.c,i d.V,i d.W⟩

theorem Smooth.restZ (d : Smooth D y) (h : ContDiffAt ℝ ∞ e y) (l : ContDiffAt ℝ ∞ x y)
    (u : (D y).z ≠ 0) (v : (D y).value (e y) ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry fun p => Scale.restZ (x p) (e p) (D p)) (y,0) := by
  have f : ContDiffAt ℝ ∞ Prod.fst (y,(0:ℂ)) := contDiffAt_fst
  apply d.shifted.remainder (h.comp _ f) _ _ (l.comp _ f)
  · simpa only [Function.comp_apply,shift_value,add_zero] using v
  · simpa only [shift,add_zero] using u

theorem Smooth.jacZ (d : Smooth D y) (h : ContDiffAt ℝ ∞ e y) (l : ContDiffAt ℝ ∞ x y)
    (u : (D y).z ≠ 0) (v : (D y).value (e y) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => Scale.jacZ (x p) (e p) (D p)) y :=
  differential_smooth (d.restZ h l u v)

end Scale

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.shifted
#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.restZ
#print axioms MigrationGeometry.Carrier.Modulation.Scale.Smooth.jacZ

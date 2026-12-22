import Migration.Carrier.Macro.AdjointField

/-! # Local balance for a single complex adjoint component -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {a b M T L s t : ℝ} {c : ℝ → ℝ → ℝ}

namespace Field
variable (f : Field a b) (g : Reciprocal a b M T L c) (s : ℝ)

def en (t r : ℝ) := energy s (rate a (growth M T L) t) (g.w t r) (f.u t r) (f.x t r)
def dt (t r : ℝ) := change s (rate a (growth M T L) t) (growth M T L)
  (g.w t r) (g.d t r) (f.u t r) (f.x t r) (f.y t r) (f.z t r)
def fl (L k t r : ℝ) := flux s (rate a k t) L (f.u t r) (f.x t r) (f.y t r)
def dx (L k t r : ℝ) := divergence s (rate a k t) L
  (f.u t r) (f.x t r) (f.xx t r) (f.y t r) (f.z t r)
def err (c : ℝ → ℝ → ℝ) (t r : ℝ) := error s (c t r) (f.xx t r) (f.y t r)

theorem en_d (h : t ∈ Ioo a b) (r : ℝ) :
    HasDerivAt (fun v => f.en g s v r) (f.dt g s t r) t :=
  energy_d (f.tu t h r) (f.tx t h r) (rate_d a _ t) (g.td t h r) s

theorem fl_d (L k t r : ℝ) :
    HasDerivAt (f.fl s L k t) (f.dx s L k t r) r :=
  flux_d (f.xu t r) (f.x2 t r) (f.xy t r) s _ L

theorem fl_periodic (L k t : ℝ) : Function.Periodic (f.fl s L k t) (2*π) := by
  intro r
  unfold fl
  rw [f.pu t r,f.px t r,f.py t r]

theorem en_end (h : ∀ r, f.u t r = 0) (r : ℝ) : f.en g s t r = 0 := by
  simp [en,energy,h,f.end_x h]

theorem local_estimate (v : s^2=1) (h : t ∈ Ioo a b) (r : ℝ) :
    defect M (g.w t r) (f.u t r) (f.x t r) (f.err s c t r) ≤
    f.dt g s t r + 2*rate a (growth M T L) t*f.en g s t r +
      f.dx s L (growth M T L) t r :=
  point_lower (g.pos t h r).le (g.inv t h r) g.nn.1 (g.upper t h r)
    (rate_one g.growth_pos h.1.le) v (g.lower t h r) _ _ _ _ _

end Field

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.Field.local_estimate
#print axioms MigrationGeometry.Carrier.Macro.Field.en_d
#print axioms MigrationGeometry.Carrier.Macro.Field.fl_d

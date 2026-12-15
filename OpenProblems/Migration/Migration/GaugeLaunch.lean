import Migration.GaugeError

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Square

namespace Gauge
variable {f L : ℝ → ℝ} {g : ℂ} {m : ℝ} (h : Gauge f L g m)
include h

theorem third {r : ℝ} (rp : 0 < r) (t : Template r f) (x : ℝ) :
    |rootJet r ((corrected g ∘ f) ∘ L) 3 x - rootJet r f 3 (L x)| ≤ 1/10^14 := by
  obtain ⟨a,b,d,ha,hb,hd,_,e⟩ := h.jets x
  have bnd := third_error ha hb hd ((t.bend (L x)).trans (by norm_num : (19:ℝ)/10 ≤ 2))
    ((t.slope (L x)).trans (by norm_num : (19:ℝ)/10 ≤ 2)) (t.jet (L x))
  have iden : rootJet r ((corrected g ∘ f) ∘ L) 3 x =
      closedJet a b d (rootJet r f 1 (L x)) (rootJet r f 2 (L x)) (rootJet r f 3 (L x)) := by
    unfold rootJet
    rw [e]
    unfold closedJet
    field_simp
  rw [iden]
  exact bnd

theorem first {r : ℝ} (rp : 0 < r) (ru : r ≤ 263)
    (t : Template r f) {x : ℝ} (hx : x ∈ Icc 0 period) :
    |iteratedDeriv 1 ((corrected g ∘ f) ∘ L) x - iteratedDeriv 1 f x| ≤ 4/10^12 := by
  obtain ⟨a,_,d,ha,_,hd,e,_⟩ := h.jets x
  have un : |iteratedDeriv 1 f (L x)| ≤ 500 := by
    have u := t.bend (L x)
    rw [rootJet,pow_one,abs_div,abs_of_pos rp,div_le_iff₀ rp] at u
    linarith only [u,ru]
  have a1 : |((1+a)*d-1)*iteratedDeriv 1 f (L x)| ≤ 8/10^18*500 := by
    rw [abs_mul]
    exact mul_le_mul (scale_error ha hd) un (abs_nonneg _) (by norm_num)
  have a2 := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (diff_jet h.smooth 1 y).hasDerivWithinAt) (C:=132000)
    (fun y _ => by rw [Real.norm_eq_abs]; exact (AngularPiece.template_bounds t rp ru y).1)
    (mem_univ x) (mem_univ (L x))
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at a2
  rw [e,show (1+a)*d*iteratedDeriv 1 f (L x)-iteratedDeriv 1 f x =
    ((1+a)*d-1)*iteratedDeriv 1 f (L x)+(iteratedDeriv 1 f (L x)-iteratedDeriv 1 f x) by ring]
  exact (abs_add_le ..).trans ((add_le_add a1 a2).trans (by linarith only [h.displacement hx]))

end Gauge

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.third
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Gauge.first

import Migration.Carrier.ProfileRange

/-! # Convergence of the length and quadratic curvature integrals on the fast scale -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {Z : ℝ → ℂ} {X : ℕ → ℝ → ℂ}

theorem fast_cont {Y : ℝ → ℂ} (n : ℕ) (c : ContDiff ℝ 2 Y) : Continuous (fast n Y) := by
  have d : ContDiff ℝ 1 (deriv Y) := c.deriv'
  have a : Continuous (data Y) :=
    (c.continuous_deriv (by decide)).prodMk (d.continuous_deriv le_rfl)
  exact a.comp (continuous_const.mul continuous_id)

theorem Match.speed_mean (h : Match Z X) :
    Tendsto (fun n => prim (fun s => ‖(fast n (X n) s).1‖) (2*π)) atTop
      (𝓝 (prim (fun s => ‖Z s‖) (2*π))) := by
  have q := h.near.map (g := fun p => ‖p.1‖) (compact_values h.cont) (in_values Z)
    (fun _ _ => continuous_fst.norm.continuousAt)
  simp only [model,velocity_norm] at q
  exact q.integral (h.smooth.mono fun n r => (fast_cont n r).fst.norm.continuousOn)
    (fun _ => h.cont.norm) tendsto_const_nhds

theorem Match.curvature_mean (h : Match Z X) :
    Tendsto (fun n => prim (fun s => density (fast n (X n) s)) (2*π)) atTop
      (𝓝 (2*stress*drift*prim (fun s => ‖Z s‖⁻¹) (2*π))) := by
  have q := h.near.map (compact_values h.cont) (in_values Z)
    (fun z u => density_cont (regular_values h.reg z u))
  have a : Continuous (fun s => ‖Z s‖⁻¹) := h.cont.norm.inv₀ (fun s => norm_ne_zero_iff.mpr (h.reg s))
  simp only [model,profile_energy] at q
  apply q.integral _ _ (carrier_average a)
  · filter_upwards [h.smooth,h.nonzero] with n c v s u
    exact ((density_cont (v s u)).comp (f := fast n (X n)) (x := s)
      (fast_cont n c).continuousAt).continuousWithinAt
  intro n
  exact ((k_cont.comp (continuous_const.mul continuous_id)).pow 2).mul a

end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.Match.speed_mean
#print axioms MigrationGeometry.Carrier.Repeat.Match.curvature_mean

import Migration.Carrier.Evolution.IntegralContinuity

/-! # The Leibniz rule with continuous data on a forward or backward time triangle -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : ℝ × ℝ → E} {a b : ℝ}
variable [CompleteSpace E]

theorem edge_deriv (c : Continuous F) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in t..u, F (u,s)) (F (t,t)) t := by
  let H (p : ℝ × ℝ) := F (p.1,(p.1-t)*p.2+t)
  have m : Continuous H := c.comp (continuous_fst.prodMk
    (((continuous_fst.sub continuous_const).mul continuous_snd).add continuous_const))
  have a := (fixed_continuous m (show (0:ℝ) ≤ 1 by norm_num)).tendsto t
  have v : (∫ s in (0:ℝ)..1, H (t,s)) = F (t,t) := by simp [H]
  rw [v] at a
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (tendsto_nhdsWithin_of_tendsto_nhds a).congr'
  apply Filter.Eventually.mono self_mem_nhdsWithin
  intro x hx
  have j : x-t ≠ 0 := sub_ne_zero.mpr hx
  rw [slope_def_module]
  dsimp only
  rw [intervalIntegral.integral_same,sub_zero,affine_integral (fun s => F (x,s)) t x,
    inv_smul_smul₀ j]

theorem triangle_deriv (c : Continuous F) (g : Continuous G)
    (d : ∀ t s, HasDerivAt (fun u => F (u,s)) (G (t,s)) t)
    (a t : ℝ) :
    HasDerivAt (fun u => ∫ s in a..u, F (u,s)) (F (t,t) + ∫ s in a..t, G (t,s)) t := by
  apply ((edge_deriv c t).add (fixed_deriv c g d a t t)).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  have h : Continuous (fun s => F (x,s)) := c.comp (continuous_const.prodMk continuous_id)
  dsimp only [Pi.add_apply]
  rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable ..)
    (h.intervalIntegrable ..)]

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.edge_deriv
#print axioms MigrationGeometry.Carrier.Evolution.triangle_deriv

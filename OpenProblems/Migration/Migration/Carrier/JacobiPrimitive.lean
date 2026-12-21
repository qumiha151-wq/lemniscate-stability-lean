import Migration.Carrier.RemovableFlux

/-! # A monotone primitive for normal variations fixing the first variation of angle width -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}

def acc (c s : ℝ) :=
  (∫ y in (0:ℝ)..s, V.v y * V.J y) - stress*c^2*X s - V.flux c s

theorem first_d (s : ℝ) :
    HasDerivAt (fun x => ∫ y in (0:ℝ)..x, V.v y * V.J y) (V.v s * V.J s) s := by
  have b := V.cv.mul V.cJ
  exact intervalIntegral.integral_hasDerivAt_right (b.intervalIntegrable _ _)
    (b.stronglyMeasurableAtFilter _ _) b.continuousAt

theorem acc_d (c : ℝ) (j : k s ≠ 0) :
    HasDerivAt (V.acc c) (V.residual c s ^ 2) s := by
  apply (((V.first_d s).sub ((X_d s).const_mul (stress*c^2))).sub (V.flux_d c j)).congr_deriv
  have q := stress_pos
  unfold tx
  field_simp
  ring

theorem monotone (ha : k a = 0) (hb : k b = 0)
    (e : V.u a = c) (f : V.u b = c) (j : ∀ y ∈ Ioo a b, k y ≠ 0) :
    MonotoneOn (V.acc c) (Icc a b) := by
  have w (s : ℝ) (h : s ∈ interior (Icc a b)) := V.acc_d c (j s (by rwa [interior_Icc] at h))
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) _
    (fun s hs => (w s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(w s hs).deriv]; exact sq_nonneg _)
  have n := V.flux_cont ha hb e f j
  intro s hs
  exact (((V.first_d s).sub ((X_d s).const_mul (stress*c^2))).continuousAt.continuousWithinAt).sub
    (n s hs)

theorem pair_period (q : Function.Periodic V.v (2*π)) : Function.Periodic V.u (2*π) :=
  periodic_d V.dv q

theorem flux_period (q : Function.Periodic V.v (2*π)) (c : ℝ) :
    Function.Periodic (V.flux c) (2*π) := by
  have e := V.pair_period q
  have f := periodic_d V.du e
  have g := periodic_d V.dw f
  intro s
  simp only [flux,boundary,pivot,k_period s,p_period s,q s,e s,f s,g s]

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.acc_d
#print axioms MigrationGeometry.Carrier.Jet.monotone

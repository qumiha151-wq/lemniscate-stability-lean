import Migration.Carrier.PeriodicKernel

/-! # Exact integration and period defects -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


def prim (f : ℝ → ℝ) (s : ℝ) := ∫ r in (0:ℝ)..s, f r

@[simp] theorem prim_zero (f : ℝ → ℝ) : prim f 0 = 0 := intervalIntegral.integral_same

theorem prim_d (h : Continuous f) (s : ℝ) : HasDerivAt (prim f) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem prim_cont (h : Continuous f) : Continuous (prim f) :=
  continuous_iff_continuousAt.mpr fun s => (prim_d h s).continuousAt

theorem prim_shift (c : Continuous f) (p : Function.Periodic f (2*π)) (s : ℝ) :
    prim f (s+2*π) = prim f s + prim f (2*π) := by
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 s)
    (c.intervalIntegrable s (s+2*π)),p.intervalIntegral_add_eq _ 0,zero_add]

theorem prim_period (c : Continuous f) (p : Function.Periodic f (2*π)) (z : prim f (2*π) = 0) :
    Function.Periodic (prim f) (2*π) := fun s => by rw [prim_shift c p,z,add_zero]

theorem prim_eq (d : ∀ s, HasDerivAt f (g s) s) (c : Continuous g) (s : ℝ) :
    prim g s = f s - f 0 := by
  have e (t : ℝ) : HasDerivAt (fun t => prim g t - f t) 0 t := by
    exact ((prim_d c t).sub (d t)).congr_deriv (sub_self _)
  have u := zero_d e s
  rw [prim_zero] at u
  linarith

theorem prim_scale (f : ℝ → ℝ) (u s : ℝ) : prim (fun r => u * f r) s = u * prim f s :=
  intervalIntegral.integral_const_mul _ _

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.prim_eq
#print axioms MigrationGeometry.Carrier.prim_period

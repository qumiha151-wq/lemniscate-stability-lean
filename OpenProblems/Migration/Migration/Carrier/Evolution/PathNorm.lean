import Migration.Carrier.Evolution.TimeSpaces

/-! # The L¹ norm of a continuous time path equals the physical interval mass -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
variable {a b d ν M t : ℝ} {L : ℝ → ℝ → ℂ}

theorem incl_norm_of_eq (l : a ≤ b) {f : Paths a b} {g : ℝ → ℂ}
    (e : ∀ t : Icc a b, f t = g t) :
    ‖incl a b f‖ = timeMass a b g := by
  rw [L1.norm_eq_integral_norm,timeMass,intervalIntegral.integral_of_le l,
    ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  apply integral_congr_ae
  have q : ⇑(incl a b f) =ᵐ[timeMeasure a b] ⇑f :=
    ContinuousMap.coeFn_toAEEqFun (timeMeasure a b) f
  exact q.mono fun t h => congrArg norm (h.trans (e t))

theorem incl_norm (l : a ≤ b) (f : Paths a b) :
    ‖incl a b f‖ = timeMass a b (liftPath l f) :=
  incl_norm_of_eq l (fun t => (liftPath_eq l f t).symm)

theorem incl_bound (l : a ≤ b) (f : Paths a b) :
    ‖incl a b f‖ ≤ (b-a)*‖f‖ := by
  rw [incl_norm l,timeMass]
  have p := intervalIntegral.integral_mono_on (μ := volume) l
    ((liftPath_cont l f).norm.intervalIntegrable ..)
    (intervalIntegrable_const (c := ‖f‖)) (fun t _ => liftPath_le l f t)
  rwa [intervalIntegral.integral_const,smul_eq_mul] at p

theorem path_bound {f : Paths a b} (u : 0 ≤ M)
    (v : ∀ t : Icc a b, ‖f t‖ ≤ M) : ‖f‖ ≤ M :=
  (ContinuousMap.norm_le _ u).mpr v

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.incl_norm
#print axioms MigrationGeometry.Carrier.Evolution.incl_bound

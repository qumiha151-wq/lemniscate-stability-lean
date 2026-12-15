import Migration.SlopeTrace
import Migration.SlopeFamily
import Migration.SlopeEnds

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {D : Panel} {r T l b : ℝ} {B : ℝ → ℝ}

/-- The comparison itself takes place strictly inside an interval.
Its conclusion holds at the endpoints, including an orbit of zero age. -/
theorem window_change (lb : l ≤ b) (rp : 0 < r)
    (age : ∀ v ∈ Ioo l b, T < D.t v) (cb : ContinuousOn B (Icc l b))
    (db : ∀ v ∈ Ioo l b, DifferentiableAt ℝ B v)
    (control : ∀ v ∈ Ioo l b, ∃ R M h : ℝ, 0 ≤ M ∧
      JacobiBounds (D.orbit v (D.t v - T)) (response D.run.B (deriv D.t v) v (D.t v-T))
        r R M h ∧
      (2 + period/2*r*2)*(r*2*M/R) + (2*M/h^5 + (r*2)^2*(2*M/h))/(R*r) ≤ deriv B v) :
    Shifted (D.traceAt r T b) (D.traceAt r T l) (B b - B l) := by
  obtain ⟨C,e,p,n⟩ := slice_family D age
  have bound (v : ℝ) (hv : v ∈ Ioo l b) : ∃ M h : ℝ, 0 ≤ M ∧
      JacobiBounds (C.position v) (C.frameNormal v) r (speed (C.position v) 0) M h ∧
      (2 + period/2*r*2)*(r*2*M/speed (C.position v) 0) +
      (2*M/h^5 + (r*2)^2*(2*M/h))/(speed (C.position v) 0*r) ≤ deriv B v := by
    obtain ⟨R,M,h,nn,j,z⟩ := control v hv
    refine ⟨M,h,nn,?_⟩
    have eq : C.position v = D.orbit v (D.t v - T) := by rw [e]; rfl
    rw [eq,n v hv,j.curve.speed_eq]
    exact ⟨j,z⟩
  have un (v : ℝ) (hv : v ∈ Ioo l b) :
      ∀ x, speed (C.position v) x = speed (C.position v) 0 := by
    obtain ⟨_,_,_,j,_⟩ := bound v hv
    exact j.curve.speed_eq
  have eq (v : ℝ) (hv : v ∈ Ioo l b) : D.traceAt r T v = anchored C r v :=
    D.traceAt_family r T C e (age v hv) (un v hv)
  apply shifted_ends lb (D.traceAt_cont ..) cb
  · intro v hv
    rw [eq v hv]
    exact anchored_periodic C p r hv
  · intro x y hx xy hy
    have sub : Icc x y ⊆ Ioo l b := fun _ h => ⟨hx.trans_le h.1,h.2.trans_lt hy⟩
    rw [eq x (sub (left_mem_Icc.mpr xy)),eq y (sub (right_mem_Icc.mpr xy))]
    exact family_change C p rp xy sub un db bound

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.window_change

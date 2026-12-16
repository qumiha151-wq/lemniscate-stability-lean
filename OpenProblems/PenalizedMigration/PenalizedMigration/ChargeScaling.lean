import PenalizedMigration.ChargeClosed
import PenalizedMigration.ChargeTube

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

open Parametric GeometricRate

variable {h : ℝ} {n : ℕ} {θ : ℝ → ℝ → ℝ}
  {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

private theorem evaluation (Y : ℝ → ℝ → ℝ → ℂ)
    (q : PlaneJets h 0 (fun z t => Y z.1 t z.2)) (ht : h ∈ Icc 0 h) :
    Continuous (Function.uncurry (fun a => Y a h)) :=
  q.continuous.comp (continuous_id.prodMk (continuous_const (y:=(⟨h,ht⟩:Icc 0 h))))

theorem dilate (b : ℂ) (r c : ℝ) (f : ℝ → ℝ → ℝ) (m : ℝ → ℝ) (t x : ℝ) :
    plane ((c:ℂ)*b) (c*r) f m t x = (c:ℂ)*plane b r f m t x := by
  have eq (u : ℝ) : scaleR (c*r) f m u = c * scaleR r f m u := mul_assoc ..
  simp only [plane,positionFromPhase,track,density,eq,Complex.ofReal_mul,mul_assoc,
    intervalIntegral.integral_const_mul,mul_add]

/-- A strict event persists under a small dimensionless penalty. -/
theorem robust (p : Deformation h θ A M) (hh : 0<h) (b : ℂ) (r : ℝ)
    (closed : ∀ a, Function.Periodic (plane b r (A a) (M a) 0) period)
    (low : ∀ x, (nativeX b r θ h x).im < 0) :
    ∀ᶠ a in 𝓝 0, M a 0 = a ∧ ∀ x, (plane b r (A a) (M a) h x).im < 0 := by
  let Y := fun a => plane b r (A a) (M a) h
  have ht : h ∈ Icc 0 h := ⟨hh.le,le_rfl⟩
  have c : Continuous (Function.uncurry Y) :=
    evaluation (fun u => plane b r (A u) (M u)) (p.plane 0 b r) ht
  have q : ∀ x, (Y 0 x).im < 0 := by
    simpa only [Y,plane_free p b r ht] using low
  exact p.parameter.and (tube c (fun a => plane_periodic p b r a (closed a) ht) q)

theorem fit {r a lam : ℝ} (hr : 0<r) (ha : 0<a) (hl : 0<lam) :
    ∃ c : ℝ, 0<c ∧ a/(c*r)^2 = lam := by
  refine ⟨Real.sqrt (a/lam)/r, by positivity, ?_⟩
  rw [div_mul_cancel₀ _ hr.ne',Real.sq_sqrt (by positivity)]
  field_simp

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.dilate
#print axioms MigrationGeometry.RestartDuhamel.Charge.robust
#print axioms MigrationGeometry.RestartDuhamel.Charge.fit

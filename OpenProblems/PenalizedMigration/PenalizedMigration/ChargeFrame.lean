import PenalizedMigration.ChargePlane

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

open Flow RestartTube

theorem geometric_frame {γ : ℝ → ℂ} {R : ℝ} {f : ℝ → ℝ}
    (sm : ContDiff ℝ ∞ f) (pos : 0<R)
    (dx : ∀ y, deriv γ y = (R:ℂ)*direction (f y)) (x : ℝ) (lam : ℝ) :
    tangent γ x = direction (f x) ∧
    perpendicular f (lam * R^2) x = -R^3 * (force γ x - lam * curvature γ x) := by
  have v (y : ℝ) : speed γ y = R := by
    rw [speed,dx,norm_mul,ProjectedAngle.unit_direction,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  have B : AngularSlice γ (fun y => direction (f y)) (iteratedDeriv 1 f) (iteratedDeriv 2 f) R := by
    refine ⟨pos,dx,fun y => ProjectedAngle.unit_direction _,fun y => direction_rate ?_,diff_jet sm 1⟩
    simpa only [iteratedDeriv_zero] using diff_jet sm 0 y
  have k := (B.components x).1
  have ks := funext (fun y => (B.components y).2)
  constructor
  · rw [tangent,arcDerivative,v,dx,Complex.real_smul,Complex.ofReal_inv]
    have nz : (R:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    exact inv_mul_cancel_left₀ nz _
  · rw [perpendicular,normalRate,force,curvatureSecond,arcDerivative,v,k,ks,((diff_jet sm 2 x).div_const (R^2)).deriv]
    simp only [smul_eq_mul]
    field_simp [pos.ne']
    ring

variable (p : Deformation h θ A M)
include p

theorem native_law (b : ℂ) {r : ℝ} (hr : 0<r) (a : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 h) (x : ℝ) :
    let X := plane b r (A a) (M a)
    let R := scaleR r (A a) (M a) t
    let lam := M a 0 / r^2
    HasDerivAt (fun u => X u x)
      ((R*tangential (A a t) (M a t) x) • tangent (X t) x -
        (R^4*(force (X t) x - lam * curvature (X t) x)) • normal (X t) x) t := by
  let X := plane b r (A a) (M a)
  let R := scaleR r (A a) (M a) t
  obtain ⟨tan,nor⟩ := geometric_frame (γ:=X t) (p.smooth a t) (scale_pos hr (A a) (M a) t)
    (fun y => (slice_derivative p b r a t y).deriv) x (M a 0 / r^2)
  rw [←p.conserved hr a (Ioo_subset_Icc_self ht)] at nor
  apply (plane_rate p b r a ht x).congr_deriv
  simp only [X,motion,normal,tan,nor,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
  ring

theorem native_regular (b : ℂ) {r : ℝ} (hr : 0<r) (a t : ℝ) :
    ContDiff ℝ ∞ (plane b r (A a) (M a) t) ∧
      ∀ x, deriv (plane b r (A a) (M a) t) x ≠ 0 := by
  have d := slice_derivative p b r a t
  constructor
  · apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (d x).differentiableAt,?_⟩
    rw [show deriv (plane b r (A a) (M a) t)=_ from funext fun x => (d x).deriv]
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (p.smooth a t)).mul contDiff_const))
  · intro x
    rw [(d x).deriv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos hr _ _ t).ne') (Complex.exp_ne_zero _)

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.geometric_frame
#print axioms MigrationGeometry.RestartDuhamel.Charge.native_law
#print axioms MigrationGeometry.RestartDuhamel.Charge.native_regular

import Migration.AngularClosedTrace
import Migration.ProjectedInitialAngle

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow GeometricRate PhysicalModes RestartTube

variable {a b : ℝ} {r : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}

private theorem first {f : ℝ → ℝ} (sm : ContDiff ℝ 4 f) (k : ℕ) (hk : k<4) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (sm.differentiable_iteratedDeriv k (by exact_mod_cast hk) x).hasDerivAt

theorem position_time (S : SmoothNative a b r θ) (p : ℝ → ℂ)
    {t : ℝ} (ht : t ∈ Ioo a b) (base : HasDerivAt p ((r t:ℂ)*velocity (θ t) 0) t) (x : ℝ) :
    HasDerivAt (fun s => positionFromPhase p r θ s x) ((r t:ℂ)*velocity (θ t) x) t := by
  let Z := fun s => ∫ y in 0..x, density r θ s y
  let W := fun y => (r t:ℂ)*velocity (θ t) y
  have d (L : ℂ →L[ℝ] ℝ) : HasDerivAt (fun s => L (Z s)) (L (W x-W 0)) t := by
    rw [map_sub]
    apply (primitive_time isOpen_Ioo S.densityC1 ht (S.slice t (Ioo_subset_Icc_self ht))
      (S.radiusRate t ht) (S.angleRate t ht) L x).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have c : Continuous (density r θ s) := S.densityContinuous.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨Ioo_subset_Icc_self hs,mem_univ _⟩)
    exact (L.intervalIntegral_comp_comm (c.intervalIntegrable 0 x)).symm
  have dr := (d Complex.reCLM).ofReal_comp
  have di := (d Complex.imCLM).ofReal_comp.mul_const Complex.I
  have dz : HasDerivAt Z (W x-W 0) t := by
    simpa only [Pi.add_def,Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] using dr.add di
  apply (base.add dz).congr_deriv
  dsimp only [W]
  abel

theorem reconstructed_frame (S : SmoothNative a b r θ) (p : ℝ → ℂ)
    {t : ℝ} (ht : t ∈ Icc a b) (pos : 0 < r t) (x : ℝ) :
    let γ := positionFromPhase p r θ t
    tangent γ x = direction (θ t x) ∧ normalRate (θ t) x = -(r t)^3 * force γ x := by
  let γ := positionFromPhase p r θ t
  let f := θ t
  have sm := S.slice t ht
  have c : Continuous (density r θ t) := S.densityContinuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  have dx (y : ℝ) : deriv γ y = (r t:ℂ)*direction (f y) := by
    exact ((intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 y)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add (p t)).deriv
  have v (y : ℝ) : speed γ y = r t := by
    rw [speed,dx,norm_mul,ProjectedAngle.unit_direction,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  have A : AngularSlice γ (fun y => direction (f y)) (iteratedDeriv 1 f) (iteratedDeriv 2 f) (r t) := by
    refine ⟨pos,dx,fun y => ProjectedAngle.unit_direction _,fun y => direction_rate ?_,first sm 1 (by decide)⟩
    simpa only [iteratedDeriv_zero] using first sm 0 (by decide) y
  have k := (A.components x).1
  have ks := funext (fun y => (A.components y).2)
  constructor
  · change tangent γ x = _
    rw [tangent,arcDerivative,v,dx,Complex.real_smul,Complex.ofReal_inv]
    have nz : (r t:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    exact inv_mul_cancel_left₀ nz _
  · change normalRate f x = -(r t)^3 * force γ x
    rw [normalRate,force,curvatureSecond,arcDerivative,v,k,ks,((first sm 2 (by decide) x).div_const ((r t)^2)).deriv]
    simp only [smul_eq_mul]
    field_simp [pos.ne']
    ring

/-- Native time multiplies physical velocity by r⁴. Consequently the reconstructed
immersion has the free elastic normal force and the explicitly recovered tangential drift. -/
theorem reconstructed_normal_law (S : SmoothNative a b r θ) (p : ℝ → ℂ)
    {t : ℝ} (ht : t ∈ Ioo a b) (pos : 0 < r t)
    (base : HasDerivAt p ((r t:ℂ)*velocity (θ t) 0) t) (x : ℝ) :
    let γ := positionFromPhase p r θ t
    HasDerivAt (fun s => positionFromPhase p r θ s x)
      ((r t*tangentRate (θ t) x) • tangent γ x - ((r t)^4*force γ x) • normal γ x) t := by
  obtain ⟨tan,n⟩ := reconstructed_frame S p (Ioo_subset_Icc_self ht) pos x
  apply (position_time S p ht base x).congr_deriv
  simp only [velocity,normal,tan,n,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
  ring

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.reconstructed_normal_law

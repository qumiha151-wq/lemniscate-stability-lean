import Migration.AngularFourthGain
import Migration.RestartFieldPrimitive

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Field

variable {h : ℝ}

theorem spatial_four_jets (x y : Spectrum h) (fy : ∀ n, y n = fourthWeight n • x n)
    (t : Icc (0:ℝ) h) (s : ℝ) :
    HasDerivAt (field (secondRate x) t) (field (primitive y) t s) s ∧
    HasDerivAt (field (primitive y) t) (field y t s) s := by
  have co (n : ℤ) : y n t = (fourthWeight n:ℂ)*x n t := by rw [fy];rfl
  constructor
  · apply field_hasDerivAt
    intro n
    change primitiveSymbol n*y n t = Complex.I*(n:ℂ)*(secondSymbol n*x n t)
    rw [co]
    by_cases z : n=0
    · simp [z,primitiveSymbol]
    have nz : (n:ℂ)≠0 := by exact_mod_cast z
    unfold primitiveSymbol secondSymbol fourthWeight
    push_cast
    field_simp [nz]
  · have zero : y 0 t=0 := by rw [co]; simp [fourthWeight]
    simpa only [zero,sub_zero] using primitive_deriv y t s

/-- The fixed point is a C⁴ spatial angle on the closed time slab and its
fourth derivative is jointly continuous up to both time endpoints. -/
theorem smooth_mild_slice {h : ℝ} (hh : 0<h) (d : Data) (x : Spectrum h)
    (init : Summable (fun n : ℤ => ((n:ℝ)^4/(1+(n:ℝ)^2))*‖d n‖)) (fixed : picard hh d x=x) :
    (∀ t, ContDiff ℝ 4 (AngularReality.reconstructedAngle x t)) ∧
      Continuous (fun z : Icc (0:ℝ) h × ℝ => iteratedDeriv 4 (AngularReality.reconstructedAngle x z.1) z.2) := by
  obtain ⟨y,fy⟩ := fixed_fourth_spectrum hh d x init fixed
  have jets := spatial_four_jets x y fy
  have eq (t : Icc (0:ℝ) h) :
      iteratedDeriv 4 (AngularReality.reconstructedAngle x t) = field y t := by
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    rw [show deriv (AngularReality.reconstructedAngle x t) = _ from funext (fun s => (first_angle_deriv x t s).deriv),
      show deriv (field (tangentRate x) t) = _ from funext (fun s => (second_angle_deriv x t s).deriv),
      show deriv (field (secondRate x) t) = _ from funext (fun s => (jets t s).1.deriv)]
    exact funext (fun s => (jets t s).2.deriv)
  constructor
  · intro t
    have c : ContDiff ℝ 0 (field y t) := contDiff_zero.mpr (field_joint_continuous y |>.comp
      (continuous_const.prodMk continuous_id))
    have step {f g : ℝ → ℂ} {k : ℕ} (dg : ∀ s, HasDerivAt f (g s) s) (cg : ContDiff ℝ k g) :
        ContDiff ℝ (k+1) f := by
      apply contDiff_succ_iff_deriv.mpr
      refine ⟨fun s => (dg s).differentiableAt,?_,?_⟩
      · simp
      · rwa [show deriv f = g from funext (fun s => (dg s).deriv)]
    exact step (first_angle_deriv x t) (step (second_angle_deriv x t)
      (step (fun s => (jets t s).1) (step (fun s => (jets t s).2) c)))
  · simpa only [eq] using field_joint_continuous y

end MigrationGeometry.RestartDuhamel.Field
#print axioms MigrationGeometry.RestartDuhamel.Field.smooth_mild_slice

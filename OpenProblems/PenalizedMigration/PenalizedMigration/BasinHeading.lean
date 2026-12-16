import PenalizedMigration.BasinChange

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! Compare two periodic angle lifts using only the initial unit tangents.
We make a constant adjustment on the entire period. -/

def offset (f g : ℝ → ℝ) :=
  Complex.arg (direction (g 0)/direction (f 0)) - g 0 + f 0

def align (f g : ℝ → ℝ) : ℝ → ℝ := fun x => g x + offset f g

theorem direction_ne (v : ℝ) : direction v ≠ 0 := Complex.exp_ne_zero _

theorem arg_dir {z : ℂ} (hz : ‖z‖ = 1) : direction z.arg = z := by
  simpa only [hz,Complex.ofReal_one,one_mul,direction] using Complex.norm_mul_exp_arg_mul_I z

theorem aligned (f g : ℝ → ℝ) (x : ℝ) :
    direction (align f g x) = direction (g x) := by
  have hz : ‖direction (g 0)/direction (f 0)‖=1 := by
    rw [norm_div,ProjectedAngle.unit_direction,ProjectedAngle.unit_direction,div_one]
  have k : direction (offset f g) = 1 := by
    apply mul_right_cancel₀ (direction_ne (g 0))
    rw [←add_angle,one_mul,offset,show
        (direction (g 0) / direction (f 0)).arg - g 0 + f 0 + g 0 =
        (direction (g 0) / direction (f 0)).arg + f 0 by ring,
      add_angle,arg_dir hz,div_mul_cancel₀ _ (direction_ne (f 0))]
  rw [align,add_angle,k,mul_one]

theorem initial_gap {a : ℝ} (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ f g : ℝ → ℝ,
      dist (direction (g 0)) (direction (f 0)) < d → |(align f g - f) 0| < a := by
  have c := Complex.continuousAt_arg Complex.one_mem_slitPlane
  obtain ⟨d,hd,lim⟩ := Metric.continuousAt_iff.mp c a ha
  refine ⟨d,hd,?_⟩
  intro f g h
  have q : dist (direction (g 0)/direction (f 0)) 1 < d := by
    rw [dist_eq_norm,div_sub_one (direction_ne (f 0)),norm_div,
      ProjectedAngle.unit_direction,div_one]
    rwa [dist_eq_norm] at h
  have v := lim q
  rw [Real.dist_eq,Complex.arg_one,sub_zero] at v
  rw [Pi.sub_apply,align,offset,show g 0 +
    ((direction (g 0) / direction (f 0)).arg - g 0 + f 0) - f 0 =
    (direction (g 0) / direction (f 0)).arg by ring]
  exact v

theorem align_chart {y : ℝ → ℂ} {g : ℝ → ℝ} {R : ℝ} (q : Chart y R g) (f : ℝ → ℝ) :
    Chart y R (align f g) := by
  refine ⟨q.1,q.2.1,?_,q.2.2.2.1.add contDiff_const,?_⟩
  · exact fun x => congrArg (· + offset f g) (q.2.2.1 x)
  · intro x
    rw [aligned]
    exact q.2.2.2.2 x

theorem align_third {g : ℝ → ℝ} (sg : ContDiff ℝ ∞ g) (f : ℝ → ℝ) :
    iteratedDeriv 3 (align f g) = iteratedDeriv 3 g := by
  have d : deriv (align f g) = deriv g := by
    funext x
    exact (((sg.differentiable (by simp) x).hasDerivAt).add_const (offset f g)).deriv
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,d]

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.aligned
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.initial_gap
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.align_chart
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.align_third

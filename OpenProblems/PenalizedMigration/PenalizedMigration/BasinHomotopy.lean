import PenalizedMigration.BasinSelf

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Flow
namespace Four

/-- A C⁴ ball in the original parametrization, relative only to smooth
periodic maps. Regularity and turning number are consequences. -/
structure Within (γ : ℝ → ℂ) (ε : ℝ) (y : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ y
  periodic : Function.Periodic y period
  bound : ∀ j : ℕ, j ≤ 4 → ∀ x, dist (iteratedDeriv j y x) (iteratedDeriv j γ x) < ε

variable {γ y : ℝ → ℂ} {r ε : ℝ} {f : ℝ → ℝ}

theorem Within.velocity (n : Within γ ε y) (x : ℝ) :
    dist (deriv y x) (deriv γ x) < ε := by
  simpa only [iteratedDeriv_one] using n.bound 1 (by decide) x

theorem Within.speed (n : Within γ ε y) (x : ℝ) : |speed y x - speed γ x| < ε := by
  have v := n.velocity x
  rw [dist_eq_norm] at v
  exact (abs_norm_sub_norm_le _ _).trans_lt v

def line (γ y : ℝ → ℂ) (t x : ℝ) := γ x + t • (y x - γ x)

theorem line_regular (c : Chart γ r f) (n : Within γ ε y) (small : 2*ε ≤ r)
    (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) (x : ℝ) : deriv (line γ y t) x ≠ 0 := by
  have u := ((c.loop.smooth.differentiable (by simp)) x).hasDerivAt
  have v := ((n.smooth.differentiable (by simp)) x).hasDerivAt
  have w : HasDerivAt (line γ y t) (deriv γ x + t • (deriv y x - deriv γ x)) x :=
    u.add ((v.sub u).const_smul t)
  have b : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
  have ne := n.velocity x
  rw [dist_eq_norm] at ne
  have d : ‖t • (deriv y x-deriv γ x)‖ < ‖deriv γ x‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    change _ < speed γ x
    rw [c.speed_eq x]
    exact ((mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left ne (by norm_num))).trans_le small
  rw [w.deriv]
  intro e
  rw [show t • (deriv y x-deriv γ x) = -deriv γ x from eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans e),norm_neg] at d
  exact lt_irrefl _ d

theorem lifted_loop (c : Chart γ r f) (n : Within γ ε y) (small : 2*ε ≤ r) :
    Loop y := by
  let D : SmoothPeriodicImmersion (Ioo (-1:ℝ) 2) := {
    time_open := isOpen_Ioo
    period := period
    period_pos := period_pos
    position := line γ y
    joint_smooth := by
      have a := c.loop.smooth.comp (contDiff_snd (E:=ℝ))
      have b := n.smooth.comp (contDiff_snd (E:=ℝ))
      exact (a.add (contDiff_fst.smul (b.sub a))).contDiffOn
    periodic := fun t _ x => by simp only [line,n.periodic x,c.2.1 x]
    immersion := line_regular c n small }
  have a : (0:ℝ) ∈ Ioo (-1:ℝ) 2 := by constructor <;> norm_num
  have b : (1:ℝ) ∈ Ioo (-1:ℝ) 2 := by constructor <;> norm_num
  have init : D.position 0 = γ := funext fun x => by
    change line γ y 0 x = _
    simp [line]
  have fin : D.position 1 = y := funext fun x => by
    change line γ y 1 x = _
    simp [line]
  have reg := D.immersion 1 b
  rw [fin] at reg
  refine ⟨n.periodic,n.smooth,reg,?_⟩
  have eq := MaterialAngle.angle_jump D ordConnected_Ioo a b 0 0
  simp only [MaterialAngle.angle,zero_add,intervalIntegral.integral_same,add_zero,
    add_sub_cancel_left,MaterialAngle.density,init,fin] at eq
  exact eq.trans c.loop.zero

end Four

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.line_regular
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.Four.lifted_loop

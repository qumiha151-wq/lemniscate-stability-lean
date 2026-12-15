import Migration.MildReference

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open Square

def atCountdown (D : Panel) (a T : ℝ) := D.orbit a (max (D.t a-T) 0)

def factorAt (D : Panel) (a T K : ℝ) := D.measureAt a T / (period*K)

/-- A snapshot in constant-speed coordinates. -/
structure View (D : Panel) (a T R : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < R
  speed_eq : ∀ x, speed (D.atCountdown a T) x = R
  first : ∀ x, curvature (D.atCountdown a T) x = iteratedDeriv 1 f x / R
  third : ∀ x, curvatureSecond (D.atCountdown a T) x = iteratedDeriv 3 f x / R^3

variable {D : Panel} {a T R K r : ℝ} {f : ℝ → ℝ}

theorem View.measure (h : View D a T R f) : D.measureAt a T = period*R :=
  constant_measure h.speed_eq

theorem View.factor (h : View D a T R f) (K : ℝ) : D.factorAt a T K = R/K := by
  rw [factorAt,h.measure,mul_div_mul_left _ _ period_pos.ne']

theorem View.curve (h : View D a T R f) (K x : ℝ) :
    D.factorAt a T K * curvature (D.atCountdown a T) x = iteratedDeriv 1 f x / K := by
  rw [h.factor,h.first]
  have := h.pos
  rw [div_mul_div_comm,mul_comm,mul_div_mul_right _ _ this.ne']

theorem View.second (h : View D a T R f) (K x : ℝ) :
    (D.factorAt a T K)^3 * curvatureSecond (D.atCountdown a T) x = iteratedDeriv 3 f x / K^3 := by
  rw [h.factor,h.third,div_pow,div_mul_div_comm,mul_comm,
    mul_div_mul_right _ _ (pow_pos h.pos 3).ne']

/-- Extract unscaled angle bounds valid on the entire line from the
closed geometric test on just one spatial period. -/
theorem View.compare {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    {j l : ℕ} {v : ℝ} (h : View (P j) a ((P l).t v) R f)
    (pf : Function.Periodic f period) (near : Nearby (P l) (u l v) r (k l) v)
    (hk : 0 < k l) (test : Enclosure P k u j l (a,v)) :
    ∃ q, Template r q ∧ (∀ x, |iteratedDeriv 1 f x - iteratedDeriv 1 q x| ≤ r/40000) ∧
      (∀ x, |iteratedDeriv 3 f x| ≤ 12*r^3) := by
  obtain ⟨φ,hφ,c⟩ := test
  obtain ⟨q,t,e⟩ := near.model φ hφ
  have pair (x : ℝ) (hx : x ∈ Icc 0 period) :
      |iteratedDeriv 1 f x - iteratedDeriv 1 q x| ≤ r/40000 ∧ |iteratedDeriv 3 f x| ≤ 12*r^3 := by
    have he := c x hx
    change max (50000*|(P j).factorAt a ((P l).t v) (k l) *
      curvature ((P j).atCountdown a ((P l).t v)) x - u l v (x+φ)|)
      (|((P j).factorAt a ((P l).t v) (k l))^3 *
      curvatureSecond ((P j).atCountdown a ((P l).t v)) x|/6) ≤ 1 at he
    rw [h.curve,h.second,max_le_iff] at he
    rw [e]
    exact transfer_scale hk near.ratio he.1 he.2
  refine ⟨q,t,circle_bound (fun x => iteratedDeriv 1 f x - iteratedDeriv 1 q x) ?_
    (fun x hx => (pair x hx).1),circle_bound _ (periodic_jet pf 3) (fun x hx => (pair x hx).2)⟩
  intro x
  dsimp only
  rw [periodic_jet pf 1 x,periodic_jet t.per 1 x]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.View.measure
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.View.factor
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.View.curve
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.View.second
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.View.compare

import Migration.Carrier.Flattening.CenteredPrimitive

/-! # The nonlinear phase rate costs only two spatial derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Flattening
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  Frequency AffineCell
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

def Levels (j : ℕ) (u : ℝ → ℝ → ℝ) :=
  ∀ k ≤ j, Envelope (fun t => iteratedDeriv k (u t))

theorem base_level (h : Envelope u) : Levels 0 u := by
  intro k l
  rw [Nat.eq_zero_of_le_zero l]
  simpa only [iteratedDeriv_zero]

theorem next_level (h : Envelope u) (d : Levels j (fun t => deriv (u t))) :
    Levels (j+1) u := by
  rintro (_|k) l
  · simpa only [iteratedDeriv_zero]
  simp only [iteratedDeriv_succ']
  exact d k (Nat.le_of_succ_le_succ l)

namespace Levels
variable (h : Levels j u) (q : Levels j v)
include h

theorem base : Envelope u := by simpa only [iteratedDeriv_zero] using h 0 (Nat.zero_le _)

theorem diff (t : ℝ) : Differentiable ℝ (u t) :=
  (h.base.smooth t).differentiable (by simp)

theorem lower (l : k ≤ j) : Levels k u := fun _ i => h _ (i.trans l)

omit h in
theorem dx (m : Levels (j+1) u) : Levels j (fun t => deriv (u t)) := by
  intro k l
  simpa only [iteratedDeriv_succ'] using m (k+1) (Nat.succ_le_succ l)

theorem scale (r : ℝ) : Levels j (fun t x => r * u t x) := by
  induction j generalizing u with
  | zero => exact base_level (h.base.scale r)
  | succ j ih =>
    apply next_level (h.base.scale r)
    have e : (fun t => deriv (fun x => r * u t x)) = fun t x => r * deriv (u t) x :=
      funext fun t => funext fun x => deriv_const_mul _ (h.diff t x)
    rw [e]
    exact ih h.dx

include q
theorem add : Levels j (fun t x => u t x + v t x) := by
  induction j generalizing u v with
  | zero => exact base_level (h.base.add q.base)
  | succ j ih =>
    apply next_level (h.base.add q.base)
    have e : (fun t => deriv (fun x => u t x + v t x)) =
        fun t x => deriv (u t) x + deriv (v t) x :=
      funext fun t => funext fun x => deriv_fun_add (h.diff t x) (q.diff t x)
    rw [e]
    exact ih h.dx q.dx

theorem mul : Levels j (fun t x => u t x * v t x) := by
  induction j generalizing u v with
  | zero => exact base_level (h.base.mul q.base)
  | succ j ih =>
    apply next_level (h.base.mul q.base)
    have e : (fun t => deriv (fun x => u t x * v t x)) =
        fun t x => deriv (u t) x * v t x + u t x * deriv (v t) x :=
      funext fun t => funext fun x => deriv_fun_mul (h.diff t x) (q.diff t x)
    rw [e]
    exact (ih h.dx (q.lower (Nat.le_succ _))).add (ih (h.lower (Nat.le_succ _)) q.dx)

omit q

theorem recenter : Levels j (fun t => center (u t)) := by
  cases j with
  | zero => exact base_level h.base.recenter
  | succ j =>
    apply next_level h.base.recenter
    simp only [center_d]
    exact h.dx

theorem primitive : Levels (j+1) (fun t => center (anti (u t))) := by
  apply next_level h.base.primitive
  have d (t : ℝ) : deriv (anti (u t)) = center (u t) :=
    funext fun x => (anti_d (h.base.smooth t).continuous x).deriv
  simp only [center_d,d]
  exact h.recenter

end Levels

def grades (j : ℕ) (θ : ℝ → ℝ → ℝ) := Levels j (fun t => iteratedDeriv 1 (θ t))

theorem stress_levels (h : grades (j+1) θ) :
    Levels j (fun t => AngleRecovery.stress (θ t)) := by
  have a := Levels.lower h (Nat.le_succ j)
  have b : Levels j (fun t => iteratedDeriv 2 (θ t)) := by
    simpa only [← iteratedDeriv_succ] using Levels.dx h
  have w := (b.mul b).add (((a.mul a).mul (a.mul a)).scale (-(1/2)))
  convert w using 1
  funext t x
  unfold AngleRecovery.stress
  ring

theorem forcing_levels (h : grades (j+1) θ) :
    Levels j (fun t => phaseNonlin (θ t)) := by
  have a := Levels.lower h (Nat.le_succ j)
  have b : Levels j (fun t => iteratedDeriv 2 (θ t)) := by
    simpa only [← iteratedDeriv_succ] using Levels.dx h
  have e := (stress_levels h).primitive.lower (Nat.le_succ _)
  have w := (((a.mul a).scale (-(5/2))).mul b).add (a.mul e)
  convert w using 1
  funext t x
  rw [phaseNonlin,pow_two]
  rfl

end Flattening

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Flattening.Levels.mul
#print axioms MigrationGeometry.Carrier.Flattening.Levels.primitive
#print axioms MigrationGeometry.Carrier.Flattening.forcing_levels

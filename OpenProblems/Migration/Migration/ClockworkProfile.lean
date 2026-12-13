import Migration.ClockworkShape

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle



namespace Square

/-- A field of the reference solution. Its derivative is expressed in
units of 1/k, independently of the length of the orbit under study. -/
structure ModelField (k : ℝ) where
  val : ℝ → ℝ
  grad : ℝ → ℝ
  rate : ∀ x, HasDerivAt val (k * grad x) x
  cont : Continuous grad
  per : Function.Periodic val period

/-- These inequalities involve only reference data. -/
structure Profile (k : ℝ) (f : ℝ → ℝ) where
  u : ModelField k
  t : ModelField k
  a : ModelField k
  b : ModelField k
  c : ModelField k
  V : ℝ
  H : ℝ
  B : ℝ
  m : ℝ
  name : u.val = f
  link : u.grad = t.val
  t_bound : ∀ x, |t.val x| ≤ 3/2
  jet : ∀ x, |t.grad x| ≤ 5/2
  u_bound : ∀ x, |u.val x| ≤ V
  a_bound : ∀ x, |a.val x| ≤ H
  b_bound : ∀ x, |b.val x| ≤ B
  ref0 : ∀ x, |m01 (u.val x) (t.val x) (b.grad x) (c.val x) (b.val x) (a.val x)| + m ≤
      m00 (u.val x) (t.val x) (c.grad x) (b.val x)
  ref1 : ∀ x, |m01 (u.val x) (t.val x) (b.grad x) (c.val x) (b.val x) (a.val x)| + m ≤
      m11 (u.val x) (a.grad x) (b.val x) (a.val x)
  size : V ≤ 2
  budget : shiftCost V H B ≤ m

variable {Y : ℝ → ℂ} {σ k : ℝ} {f : ℝ → ℝ}

def ModelField.move (b : ModelField k) (r : ∀ x, speed Y x / σ = k) (θ : ℝ) :
    Field Y σ where
  val x := b.val (x+θ)
  grad x := b.grad (x+θ)
  rate x := by
    rw [r]
    exact ((b.rate (x+θ)).comp x ((hasDerivAt_id' x).add_const θ)).congr_deriv (mul_one _)
  cont := b.cont.comp (continuous_id.add continuous_const)
  ends := by rw [zero_add,add_comm]; exact b.per θ

def Profile.move (p : Profile k f) (r : ∀ x, speed Y x / σ = k) (θ : ℝ) :
    Baseline Y σ where
  u := p.u.move r θ
  t := p.t.move r θ
  a := p.a.move r θ
  b := p.b.move r θ
  c := p.c.move r θ
  V := p.V
  H := p.H
  B := p.B
  m := p.m
  t_bound x _ := p.t_bound (x+θ)
  jet x := p.jet (x+θ)
  u_bound x _ := p.u_bound (x+θ)
  a_bound x _ := p.a_bound (x+θ)
  b_bound x _ := p.b_bound (x+θ)
  ref0 x _ := p.ref0 (x+θ)
  ref1 x _ := p.ref1 (x+θ)
  size := p.size
  budget := p.budget
  link := funext fun x => congrFun p.link (x+θ)

theorem speed_ratio (kp : 0 < k) (un : ∃ R : ℝ, 0 < R ∧ ∀ x, speed Y x = R)
    (x : ℝ) : speed Y x / (HeightWeight.moment 0 Y / (period*k)) = k := by
  obtain ⟨R,hR,h⟩ := un
  simp only [HeightWeight.moment,zero_mul,Real.exp_zero,one_mul,h,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [period_pos.ne',kp.ne',hR.ne']

end Square


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.ModelField.move
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Profile.move
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.speed_ratio

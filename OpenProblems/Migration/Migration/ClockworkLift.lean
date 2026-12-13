import Migration.ClockworkMargin

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open Flow PhysicalModes
set_option backward.isDefEq.respectTransparency false

/-- A reference curvature pair and three auxiliary fields, expressed in
the same scaled arclength coordinate as the true curvature. -/
structure Baseline (Y : ℝ → ℂ) (σ : ℝ) where
  u : Field Y σ
  t : Field Y σ
  a : Field Y σ
  b : Field Y σ
  c : Field Y σ
  V : ℝ
  H : ℝ
  B : ℝ
  m : ℝ
  t_bound : ∀ x ∈ Icc 0 period, |t.val x| ≤ 3/2
  jet : ∀ x, |t.grad x| ≤ 5/2
  u_bound : ∀ x ∈ Icc 0 period, |u.val x| ≤ V
  a_bound : ∀ x ∈ Icc 0 period, |a.val x| ≤ H
  b_bound : ∀ x ∈ Icc 0 period, |b.val x| ≤ B
  ref0 : ∀ x ∈ Icc 0 period,
    |m01 (u.val x) (t.val x) (b.grad x) (c.val x) (b.val x) (a.val x)| + m ≤
      m00 (u.val x) (t.val x) (c.grad x) (b.val x)
  ref1 : ∀ x ∈ Icc 0 period,
    |m01 (u.val x) (t.val x) (b.grad x) (c.val x) (b.val x) (a.val x)| + m ≤
      m11 (u.val x) (a.grad x) (b.val x) (a.val x)
  size : V ≤ 2
  budget : shiftCost V H B ≤ m
  link : u.grad = t.val

variable {Y : ℝ → ℂ} {σ : ℝ}

private def adjustB (b v u : Field Y σ) : Field Y σ where
  val := fun x => b.val x + 7/4*((v.val x)^2-(u.val x)^2)
  grad := fun x => b.grad x + 7/2*(v.val x*v.grad x-u.val x*u.grad x)
  rate := by
    intro x
    apply ((b.rate x).add ((((v.rate x).pow 2).sub ((u.rate x).pow 2)).const_mul
      (7/4))).congr_deriv
    simp only [Nat.reduceSub,pow_one]
    push_cast
    ring
  cont := b.cont.add (continuous_const.mul
    ((v.continuous.mul v.cont).sub (u.continuous.mul u.cont)))
  ends := by rw [b.ends,v.ends,u.ends]

private def adjustC (c v u t : Field Y σ) : Field Y σ where
  val := fun x => c.val x + (v.val x-u.val x)*t.val x
  grad := fun x => c.grad x + (v.grad x-u.grad x)*t.val x + (v.val x-u.val x)*t.grad x
  rate := by
    intro x
    apply ((c.rate x).add (((v.rate x).sub (u.rate x)).mul (t.rate x))).congr_deriv
    simp only [Pi.sub_apply]
    ring
  cont := (c.cont.add ((v.cont.sub u.cont).mul t.continuous)).add
    ((v.continuous.sub u.continuous).mul t.cont)
  ends := by rw [c.ends,v.ends,u.ends,t.ends]

/-- Transport the reference certificate using only a small error in the
curvature and its first derivative. -/
def Baseline.lift (r : Baseline Y σ) (pos : 0 < σ) (v w : Field Y σ)
    (h : v.grad = w.val)
    (close : ∀ x, |v.val x-r.u.val x| ≤ 4/100000)
    (grad : ∀ x, |w.val x-r.t.val x| ≤ 3/100)
    (curv : ∀ x, v.val x = σ * curvature Y x)
    (slope : ∀ x, w.val x = σ^2 * curvatureGradient Y x) :
    Certificate Y σ where
  pos := pos
  a := r.a
  b := adjustB r.b v r.u
  c := adjustC r.c v r.u r.t
  matrix := by
    intro x hx
    rw [←curv x,←slope x]
    simp only [adjustB,adjustC,h,r.link]
    exact stable_margin _ _ _ _ _ _ _ _ _ _ _ r.V r.H r.B r.m
      (r.ref0 x hx) (r.ref1 x hx) (close x) (grad x) (r.u_bound x hx)
      (r.t_bound x hx) (r.jet x) (r.a_bound x hx) (r.b_bound x hx) r.size r.budget

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Baseline.lift

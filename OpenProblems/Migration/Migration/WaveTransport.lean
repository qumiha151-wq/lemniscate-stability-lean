import Migration.WaveReduction

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- A point at which the scalar estimate is strict can be transported
    along any finite line segment. The barrier is negative outside its tube. -/
structure Bump where
  start : ℝ
  center : ℝ
  vel : ℝ
  r : ℝ
  A : ℝ
  k : ℝ

namespace Bump
variable (b : Bump) (t x : ℝ)
def u := x - (b.center + b.vel * (t - b.start))
def q := b.r - (b.u t x)^2
def m := b.A * Real.exp (b.k * (b.start - t))
def value := b.m t * (b.q t x)^3
def dt := b.m t * ((6*b.vel*(b.u t x)) * (b.q t x)^2 - b.k * (b.q t x)^3)
def dx := -6 * (b.m t) * b.u t x * (b.q t x)^2
def dxx := b.m t * (24 * (b.u t x)^2 * b.q t x - 6 * (b.q t x)^2)

theorem spatial : HasDerivAt (b.value t) (b.dx t x) x := by
  have h : HasDerivAt (b.u t) 1 x := (hasDerivAt_id' x).sub_const _
  have w := (((h.pow 2).const_sub b.r).pow 3).const_mul (b.m t)
  unfold dx
  convert w using 1 <;> try rfl
  simp only [q]
  norm_num
  ring

theorem spatial2 : HasDerivAt (b.dx t) (b.dxx t x) x := by
  have h : HasDerivAt (b.u t) 1 x := (hasDerivAt_id' x).sub_const _
  have w := (h.const_mul (-6 * b.m t)).mul (((h.pow 2).const_sub b.r).pow 2)
  unfold dxx
  convert w using 1 <;> try rfl
  simp only [q]
  norm_num
  ring

theorem temporal : HasDerivAt (fun s => b.value s x) (b.dt t x) t := by
  have h : HasDerivAt (fun s => b.u s x) (-b.vel) t := by
    simpa [u] using ((((hasDerivAt_id' t).sub_const b.start).const_mul b.vel).const_add
      b.center).const_sub x
  have l := ((((hasDerivAt_id' t).const_sub b.start).const_mul b.k).exp).const_mul b.A
  have w := l.mul (((h.pow 2).const_sub b.r).pow 3)
  unfold dt
  convert w using 1 <;> try rfl
  simp only [q,m]
  norm_num
  ring

theorem joint : Continuous (Function.uncurry b.value) := by
  change Continuous (fun z : ℝ × ℝ => b.value z.1 z.2)
  simp only [value,m,q,u]
  fun_prop

theorem estimate {q u r d f k : ℝ} (hr : 0 < r) (hq : 0 < q) (e : q = r - u^2)
    (hk : f^2 + 6*d^2/r + 1 ≤ k) :
    6 * u * (d*f) * q + 6 * d^2 * q < k * q^2 + 24 * d^2 * u^2 := by
  have g : 6*d^2*q ≤ 6*d^2/r*q^2 + 6*d^2*u^2 := by
    field_simp
    rw [show r = q+u^2 from by linarith]
    nlinarith only [sq_nonneg (d*u^2)]
  nlinarith only [g, sq_nonneg (3*d*u - f*q),mul_le_mul_of_nonneg_right hk (sq_nonneg q),
    sq_pos_of_pos hq, sq_nonneg (d*u)]

theorem strict (hr : 0 < b.r) (ha : 0 < b.A) (pos : 0 < b.q t x)
    (d e : ℝ) (hd : 0 < d) (hk : (b.vel/d + e)^2 + 6*d^2/b.r + 1 ≤ b.k) :
    b.dt t x < d * (e * b.dx t x + d * b.dxx t x) := by
  have est := estimate (u := b.u t x) hr pos rfl hk
  rw [show d * (b.vel/d + e) = b.vel + d*e from by rw [mul_add,mul_div_cancel₀ _ hd.ne']] at est
  have he : 0 < b.m t := mul_pos ha (Real.exp_pos _)
  unfold dt dx dxx
  linarith only [mul_lt_mul_of_pos_left est (mul_pos he pos)]

end Bump

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Bump.strict

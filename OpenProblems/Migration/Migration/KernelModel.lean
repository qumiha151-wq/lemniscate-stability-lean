import Migration.KernelMargin
import Migration.KernelSlope

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open Flow PhysicalModes
set_option backward.isDefEq.respectTransparency false

/-- Reference fields with a common diagonal margin and common bounds. -/
structure Uniform (k : ℝ) (f : ℝ → ℝ) where
  u : ModelField k
  t : ModelField k
  a : ModelField k
  b : ModelField k
  c : ModelField k
  name : u.val = f
  link : u.grad = t.val
  t_bound : ∀ x, |t.val x| ≤ 3/2
  jet : ∀ x, |t.grad x| ≤ 5/2
  u_bound : ∀ x, |u.val x| ≤ 7/4
  a_bound : ∀ x, |a.val x| ≤ 8
  b_bound : ∀ x, |b.val x| ≤ 7
  ref0 : ∀ x, |m01 (u.val x) (t.val x) (b.grad x) (c.val x) (b.val x) (a.val x)| + 1/250 ≤
      m00 (u.val x) (t.val x) (c.grad x) (b.val x)
  ref1 : ∀ x, |m01 (u.val x) (t.val x) (b.grad x) (c.val x) (b.val x) (a.val x)| + 1/250 ≤
      m11 (u.val x) (a.grad x) (b.val x) (a.val x)

variable {Y : ℝ → ℂ} {σ : ℝ}

private def bendCorrection (b v u : Field Y σ) : Field Y σ where
  val x := b.val x + 7/4*((v.val x)^2-(u.val x)^2)
  grad x := b.grad x + 7/2*(v.val x*v.grad x-u.val x*u.grad x)
  rate x := by
    apply ((b.rate x).add ((((v.rate x).pow 2).sub ((u.rate x).pow 2)).const_mul
      (7/4))).congr_deriv
    simp only [Nat.reduceSub,pow_one]
    push_cast
    ring
  cont := b.cont.add (continuous_const.mul
    ((v.continuous.mul v.cont).sub (u.continuous.mul u.cont)))
  ends := by rw [b.ends,v.ends,u.ends]

private def crossCorrection (c v u t : Field Y σ) : Field Y σ where
  val x := c.val x + (v.val x-u.val x)*t.val x
  grad x := c.grad x + (v.grad x-u.grad x)*t.val x + (v.val x-u.val x)*t.grad x
  rate x := by
    apply ((c.rate x).add (((v.rate x).sub (u.rate x)).mul (t.rate x))).congr_deriv
    simp only [Pi.sub_apply]
    ring
  cont := (c.cont.add ((v.cont.sub u.cont).mul t.continuous)).add
    ((v.continuous.sub u.continuous).mul t.cont)
  ends := by rw [c.ends,v.ends,u.ends,t.ends]

/-- Comparing the curvature with a translated model and bounding its second
arclength derivative suffice for the growth estimate on a constant-speed curve. -/
theorem Uniform.controls {k ρ : ℝ} {f : ℝ → ℝ} (r : Uniform k f) (θ : ℝ)
    (sm : ContDiff ℝ ∞ Y) (reg : ∀ x, deriv Y x ≠ 0) (per : Function.Periodic Y period)
    (uniform : ∃ R : ℝ, 0 < R ∧ ∀ x, speed Y x = R) (kp : 0 < k) (rp : 0 < ρ)
    (low : period * ρ * (999/1000) ≤ HeightWeight.moment 0 Y)
    (gap : ∀ x, |HeightWeight.moment 0 Y/(period*k)*curvature Y x-f (x+θ)| ≤ 2/100000)
    (cap : ∀ x, |(HeightWeight.moment 0 Y/(period*k))^3*curvatureSecond Y x| ≤ 6) :
    Controls Y (Panel.rate k/ρ^4) := by
  let σ := HeightWeight.moment 0 Y / (period*k)
  have le : ρ * (999/1000) / k ≤ σ := by
    apply (le_div_iff₀ (mul_pos period_pos kp)).mpr
    exact le_trans (le_of_eq (by field_simp [kp.ne'] : ρ * (999/1000) / k * (period*k) =
      period * ρ * (999/1000))) low
  have pos : 0 < σ := lt_of_lt_of_le (by positivity) le
  have ratio : ∀ x, speed Y x / σ = k := speed_ratio kp uniform
  let u := r.u.move ratio θ
  let t := r.t.move ratio θ
  have lnk : u.grad = t.val := funext fun x => congrFun r.link (x+θ)
  obtain ⟨v,w,hv,hw,hj,link⟩ := current_fields pos sm reg per
  have close (x : ℝ) : |v.val x - u.val x| ≤ 2/100000 := by
    change |v.val x - r.u.val (x+θ)| ≤ 2/100000
    rw [hv,r.name]
    exact gap x
  have top : ∀ x, |w.grad x| ≤ 6 := by rw [hj]; exact cap
  have grad := uniform_gradient pos v u w t link lnk uniform close top (fun x => r.jet (x+θ))
  refine ⟨σ, ⟨⟨pos,r.a.move ratio θ,bendCorrection (r.b.move ratio θ) v u,
    crossCorrection (r.c.move ratio θ) v u t,?_⟩⟩,?_⟩
  · intro x _
    rw [← congrFun hv x,← congrFun hw x]
    simp only [bendCorrection,crossCorrection,link,lnk]
    exact uniform_margin _ _ _ _ _ _ _ _ _ _ _ (r.ref0 (x+θ)) (r.ref1 (x+θ))
      (close x) (grad x) (r.u_bound (x+θ)) (r.t_bound (x+θ)) (r.jet (x+θ))
      (r.a_bound (x+θ)) (r.b_bound (x+θ))
  · calc
      (2:ℝ) ≤ 2 * (1005/1000) * (999/1000)^4 := by norm_num
      _ = Panel.rate k / ρ^4 * (ρ * (999/1000) / k)^4 := by
        unfold Panel.rate
        field_simp [kp.ne',rp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 4)
        (by unfold Panel.rate; positivity)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.Uniform.controls

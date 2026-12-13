import Migration.VariationBundle
import Mathlib.Algebra.QuadraticDiscriminant

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
set_option maxHeartbeats 1300000

/-- Weighted Cauchy-Schwarz, including zero weight and vanishing norms.
The discriminant argument needs no division by an integral. -/
private theorem weighted_pair {P A B : ℝ} {v f g : ℝ → ℝ}
    (hp : 0 < P) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (cv : Continuous v) (cf : Continuous f) (cg : Continuous g)
    (vp : ∀ x, 0 ≤ v x)
    (hf : (∫ x in (0:ℝ)..P, (f x)^2 * v x) ≤ A^2)
    (hg : (∫ x in (0:ℝ)..P, (g x)^2 * v x) ≤ B^2) :
    |∫ x in (0:ℝ)..P, f x * g x * v x| ≤ A*B := by
  let I := ∫ x in (0:ℝ)..P, f x * g x * v x
  have quad (t : ℝ) : 0 ≤ A^2*(t*t)+(-2*I)*t+B^2 := by
    have ca : Continuous (fun x => (t*t)*((f x)^2*v x)) :=
      continuous_const.mul ((cf.pow 2).mul cv)
    have cb : Continuous (fun x => (2*t)*(f x*g x*v x)) :=
      continuous_const.mul ((cf.mul cg).mul cv)
    have cc : Continuous (fun x => (g x)^2*v x) := (cg.pow 2).mul cv
    have cab : Continuous (fun x => (t*t)*((f x)^2*v x) - (2*t)*(f x*g x*v x)) :=
      ca.sub cb
    have h : 0 ≤ ∫ x in (0:ℝ)..P, (t*t)*((f x)^2*v x) - (2*t)*(f x*g x*v x) + (g x)^2*v x := by
      apply intervalIntegral.integral_nonneg hp.le
      intro x _
      nlinarith only [mul_nonneg (sq_nonneg (t*f x-g x)) (vp x)]
    rw [intervalIntegral.integral_add (cab.intervalIntegrable ..)
      (cc.intervalIntegrable ..),intervalIntegral.integral_sub
      (ca.intervalIntegrable ..) (cb.intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
    unfold I
    linarith only [h, mul_le_mul_of_nonneg_left hf (mul_self_nonneg t),hg]
  have d := discrim_le_zero quad
  unfold discrim at d
  exact abs_le_of_sq_le_sq (by linarith only [d]) (mul_nonneg ha hb)

/-- Control of the first variation of an exponential height integral. -/
theorem weight_bound {P α K Q D : ℝ} {W v Z k n : ℝ → ℝ}
    (hp : 0 < P) (ha : 0 ≤ α) (hk : 0 ≤ K) (hq : 0 ≤ Q) (hd : 0 ≤ D)
    (cw : Continuous W) (cv : Continuous v) (cz : Continuous Z) (ck : Continuous k)
    (cn : Continuous n) (wp : ∀ x, 0 ≤ W x) (vp : ∀ x, 0 ≤ v x)
    (nb : ∀ x, |n x| ≤ 1)
    (energy : (∫ x in (0:ℝ)..P, (k x)^2*v x) ≤ K^2)
    (norm : (∫ x in (0:ℝ)..P, (Z x)^2*v x) ≤ D^2)
    (cap : ∀ x, W x ≤ Q^2*(∫ y in (0:ℝ)..P, W y*v y)) :
    (∫ x in (0:ℝ)..P, (α*W x*n x - k x * W x)*Z x*v x) ≤
      (α*Q + K*Q^2)*D*(∫ y in (0:ℝ)..P, W y*v y) := by
  let M := ∫ y in (0:ℝ)..P, W y*v y
  have hm : 0 ≤ M :=
    intervalIntegral.integral_nonneg hp.le (fun x _ => mul_nonneg (wp x) (vp x))
  have wn : (∫ x in (0:ℝ)..P, (W x*n x)^2*v x) ≤ (Q*M)^2 := by
    calc
      _ ≤ ∫ x in (0:ℝ)..P, (Q^2*M)*(W x*v x) := by
        apply intervalIntegral.integral_mono_on hp.le
          ((((cw.mul cn).pow 2).mul cv).intervalIntegrable ..)
          ((continuous_const.mul (cw.mul cv)).intervalIntegrable ..)
        intro x _
        have hx : |W x*n x| ≤ W x := by
          rw [abs_mul,abs_of_nonneg (wp x)]
          exact mul_le_of_le_one_right (wp x) (nb x)
        have sq : (W x*n x)^2 ≤ W x*W x := by
          simpa only [sq_abs,←sq] using pow_le_pow_left₀ (abs_nonneg _) hx 2
        exact (mul_le_mul_of_nonneg_right
          (sq.trans (mul_le_mul_of_nonneg_right (cap x) (wp x))) (vp x)).trans_eq
          (mul_assoc _ _ _)
      _ = _ := by rw [intervalIntegral.integral_const_mul]; unfold M; ring
  have kw : (∫ x in (0:ℝ)..P, (k x*W x)^2*v x) ≤ (K*Q^2*M)^2 := by
    calc
      _ ≤ ∫ x in (0:ℝ)..P, (Q^2*M)^2*((k x)^2*v x) := by
        apply intervalIntegral.integral_mono_on hp.le
          ((((ck.mul cw).pow 2).mul cv).intervalIntegrable ..)
          ((continuous_const.mul ((ck.pow 2).mul cv)).intervalIntegrable ..)
        intro x _
        change (k x*W x)^2*v x ≤ (Q^2*M)^2*((k x)^2*v x)
        rw [mul_pow,←mul_assoc,mul_comm ((k x)^2)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (wp x) (cap x) 2) (sq_nonneg _)) (vp x)
      _ ≤ (Q^2*M)^2*K^2 := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left energy (sq_nonneg _)
      _ = _ := by ring
  have iw := weighted_pair hp (by positivity : 0 ≤ Q*M) hd cv (cw.mul cn) cz vp wn norm
  have ik := weighted_pair hp (by positivity : 0 ≤ K*Q^2*M) hd cv (ck.mul cw) cz vp kw norm
  simp only [Pi.mul_apply] at iw ik
  have first : Continuous (fun x => α*(W x*n x*Z x*v x)) :=
    continuous_const.mul (((cw.mul cn).mul cz).mul cv)
  have second : Continuous (fun x => k x*W x*Z x*v x) := ((ck.mul cw).mul cz).mul cv
  rw [show (fun x => (α*W x*n x-k x*W x)*Z x*v x) =
    (fun x => α*(W x*n x*Z x*v x) - k x*W x*Z x*v x) by funext x; ring,
    intervalIntegral.integral_sub (first.intervalIntegrable ..) (second.intervalIntegrable ..),
    intervalIntegral.integral_const_mul]
  change _ ≤ (α*Q + K*Q^2)*D*M
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp iw).2 ha, (abs_le.mp ik).1]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.weight_bound

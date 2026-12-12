import SolitonClassification.BernoulliAllCubic

noncomputable section
open Set Real
namespace ClosedSimilarity.ExactTurn

def K (p x : ℝ) : ℝ := √(3 * p * sin x)
def vB (p x : ℝ) : ℝ := p * cos x
def FB (p x : ℝ) : ℝ := 5 / 18 * (K p x) ^ 3
def QB (a p x : ℝ) : ℝ := 5 * K p x * vB p x / (6 * a)
def U (k p x : ℝ) : ℝ := (k ^ 2 - K p x ^ 2) / 2
def V (F p x : ℝ) : ℝ := F - FB p x
def M (a p k v F Q x : ℝ) : ℝ :=
  V F p x * (v - vB p x) - a * U k p x * (Q - QB a p x)

variable {a p k t : ℝ} {x : ℝ → ℝ}

theorem K_pos (hp : 0 < p) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) π) : 0 < K p u :=
  sqrt_pos.mpr (mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi hu.1 hu.2))

theorem K_sq (hp : 0 < p) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) π) :
    K p u ^ 2 = 3*p*sin u :=
  sq_sqrt (mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi hu.1 hu.2)).le

theorem model_integral (hp : 0 < p) (rate : p^2 = 6*a/5) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) π) :
    vB p u ^ 2 + K p u ^ 4 / 9 = 6*a/5 := by
  rw [←rate,vB,show K p u ^ 4 = (K p u ^ 2)^2 by ring,K_sq hp hu]
  linear_combination p^2 * (sin_sq_add_cos_sq u)

theorem model_slope (hp : 0 < p) (hu : x t ∈ Ioo (0:ℝ) π)
    (dx : HasDerivAt x (2*k/3) t) :
    HasDerivAt (fun s => K p (x s)) (k * vB p (x t) / K p (x t)) t := by
  have pos : 0 < 3*p*sin (x t) := mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi hu.1 hu.2)
  apply ((dx.sin.const_mul (3*p)).sqrt pos.ne').congr_deriv
  rw [K,vB]
  ring

theorem model_acceleration (hp : 0 < p) (hu : x t ∈ Ioo (0:ℝ) π)
    (dx : HasDerivAt x (2*k/3) t) :
    HasDerivAt (fun s => vB p (x s)) (-(2/9) * k * K p (x t) ^ 2) t := by
  apply (dx.cos.const_mul p).congr_deriv
  rw [K_sq hp hu]
  ring

theorem model_force (ha : 0 < a) (hp : 0 < p) (hu : x t ∈ Ioo (0:ℝ) π)
    (dx : HasDerivAt x (2*k/3) t) :
    HasDerivAt (fun s => FB p (x s)) (a * k * QB a p (x t)) t := by
  apply (((model_slope hp hu dx).pow 3).const_mul (5/18)).congr_deriv
  rw [QB]
  have pos := K_pos hp hu
  field_simp
  ring

theorem model_support (ha : 0 < a) (hp : 0 < p) (rate : p^2 = 6*a/5)
    (hu : x t ∈ Ioo (0:ℝ) π) (dx : HasDerivAt x (2*k/3) t) :
    HasDerivAt (fun s => QB a p (x s)) (k / K p (x t) - k * FB p (x t) / a) t := by
  apply ((((model_slope hp hu dx).const_mul 5).mul
    (model_acceleration hp hu dx)).div_const (6*a)).congr_deriv
  simp only [FB]
  have pos := K_pos hp hu
  field_simp
  linear_combination 810 * k * (model_integral hp rate hu)

theorem model_bound (hp : 0 < p) (rate : p^2 = 6*a/5) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) π) :
    FB p u ^ 2 ≤ 5*a*K p u ^ 2 / 6 := by
  have h := model_integral hp rate hu
  have b : 5 * a * K p u ^ 2 / 6 - FB p u ^ 2 =
      25 / 36 * (K p u * vB p u) ^ 2 := by
    rw [FB]
    linear_combination -(25/36) * K p u ^ 2 * h
  exact sub_nonneg.mp (b.symm ▸ (show 0 ≤ 25 / 36 * (K p u * vB p u) ^ 2 by positivity))

/-- Strict positivity after asymmetric splitting against the model.
The coefficient involves only the known comparison force. -/
theorem positive_form {F u d : ℝ} (ha : 0 < a) (hp : 0 < p) (rate : p^2 = 6*a/5)
    (hu : u ∈ Ioo (0:ℝ) π) (kn : 0 ≤ k)
    (eq : K p u * (k + K p u) * d =
      K p u * (k + K p u) * V F p u ^ 2 + 2 * (a * U k p u ^ 2 - FB p u * U k p u * V F p u)) :
    0 ≤ d ∧ (d = 0 → k = K p u ∧ F = FB p u) := by
  have kp := K_pos hp hu
  have rp : 0 < K p u * (k + K p u) := by positivity
  have coeff : 0 < 2 * a * (K p u * (k + K p u)) - FB p u ^ 2 := by
    linarith only [model_bound hp rate hu, mul_pos ha (sq_pos_of_pos kp),
      mul_nonneg (mul_pos ha kp).le kn]
  have sq : 2 * a * (K p u * (k + K p u)) * d =
      (2 * a * U k p u - FB p u * V F p u)^2 +
      (2 * a * (K p u * (k + K p u)) - FB p u ^ 2) * V F p u ^ 2 := by
    linear_combination 2 * a * eq
  have n₁ := sq_nonneg (2 * a * U k p u - FB p u * V F p u)
  have n₂ := mul_nonneg coeff.le (sq_nonneg (V F p u))
  have mulp : 0 < 2 * a * (K p u * (k + K p u)) := by positivity
  refine ⟨nonneg_of_mul_nonneg_right (by rw [sq]; exact add_nonneg n₁ n₂) mulp,?_⟩
  intro zero
  rw [zero,mul_zero] at sq
  have vz : V F p u = 0 := by
    by_contra ne
    linarith only [sq,n₁,mul_pos coeff (sq_pos_of_ne_zero ne)]
  rw [vz] at sq
  have uz : U k p u = 0 := by
    by_contra ne
    have nz := mul_ne_zero (show 2 * a ≠ 0 by positivity) ne
    simp only [mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at sq
    exact (sq_pos_of_ne_zero nz).ne sq
  rw [U] at uz
  exact ⟨by nlinarith [kp,kn],sub_eq_zero.mp vz⟩

end ClosedSimilarity.ExactTurn
#print axioms ClosedSimilarity.ExactTurn.positive_form

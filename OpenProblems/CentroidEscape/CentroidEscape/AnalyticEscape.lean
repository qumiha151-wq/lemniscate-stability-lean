import CentroidEscape.AnalyticMoment
import CentroidEscape.AnalyticDilation

/-! A macroscopic half-wave with one-sided transverse drift forces
centroid escape. The geometric comparison hypotheses are explicit. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace CentroidEscape.Analytic

/-- Normalized coordinates on the oscillating arc, extended by zero
to the full reference interval. The complementary moment is in
physical units and may have either sign. -/
structure WaveData where
  position : ℕ → ℝ → ℝ
  length : ℕ → ℝ
  scale : ℕ → ℝ
  width : ℕ → ℝ
  height : ℕ → ℝ → ℝ
  density : ℕ → ℝ → ℝ
  rest : ℕ → ℝ
  c : ℝ
  weight : ℝ
  ratio : ℝ
  scale_pos : ∀ n, 0 < scale n
  width_pos : ∀ n, 0 < width n
  length_pos : ∀ n, 0 < length n
  drift : 0 < c
  weight_pos : 0 < weight
  ratio_pos : 0 < ratio
  growth : Tendsto width atTop atTop
  length_limit : Tendsto (fun n => length n / scale n) atTop (𝓝 ratio)
  position_int : ∀ n, IntervalIntegrable (position n) volume 0 (length n)
  wave_int : ∀ n, IntervalIntegrable (fun x => height n x * density n x)
    volume (-(π/2)) (π/2)
  density_bound : ∀ n, ∀ x ∈ Icc (-(π/2)) (π/2), |density n x| ≤ 1
  height_limit : TendstoUniformlyOn height (fun x => c * cos x) atTop (Icc (-(π/2)) (π/2))
  density_limit : TendstoUniformlyOn density Real.cos atTop (Icc (-(π/2)) (π/2))
  rest_bound : ∃ C : ℝ, ∀ᶠ n in atTop, |rest n| ≤ C * scale n
  split : ∀ n, (∫ s in 0..length n, position n s) =
    scale n * width n * weight *
      (∫ x in -(π/2)..(π/2), height n x * density n x) + rest n

namespace WaveData
variable (w : WaveData)

def center (n : ℕ) := (∫ s in 0..w.length n, w.position n s) / w.length n

theorem negligible_return :
    Tendsto (fun n => w.rest n / (w.scale n * w.width n)) atTop (𝓝 0) := by
  obtain ⟨C,b⟩ := w.rest_bound
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x:=C)).div_atTop w.growth)
  filter_upwards [b] with n hn
  have a := w.scale_pos n
  have d := w.width_pos n
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos a d)]
  apply (div_le_div_of_nonneg_right hn (mul_pos a d).le).trans
  exact le_of_eq (by field_simp)

/-- The normalized first moment converges to a strictly positive constant. -/
theorem centroid_limit :
    Tendsto (fun n => w.center n / w.width n) atTop
      (𝓝 (w.weight * (w.c * π/2) / w.ratio)) := by
  have m := projected_moment w.wave_int w.density_bound w.height_limit w.density_limit
  have h := ((m.const_mul w.weight).add w.negligible_return).div w.length_limit w.ratio_pos.ne'
  rw [add_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  have a := w.scale_pos n
  have d := w.width_pos n
  have l := w.length_pos n
  simp only [Pi.div_apply,center,w.split n]
  field_simp

theorem centroid_unbounded : Tendsto w.center atTop atTop := by
  have p : 0 < w.weight * (w.c * π/2) / w.ratio :=
    div_pos (mul_pos w.weight_pos (div_pos (mul_pos w.drift Real.pi_pos) (by norm_num))) w.ratio_pos
  have m := w.centroid_limit.eventually (lt_mem_nhds (half_lt_self p))
  apply tendsto_atTop.2
  intro R
  let a := (w.weight * (w.c * π/2) / w.ratio) / 2
  have pa : 0 < a := half_pos p
  filter_upwards [m,w.growth.eventually_ge_atTop (R/a)] with n h1 h2
  have g : a < w.center n / w.width n := h1
  have e := (div_le_iff₀ pa).mp h2
  linarith only [e,(lt_div_iff₀ (w.width_pos n)).mp g]

/-- For every sufficiently late member of the sequence the arclength
average under homothetic expansion tends to positive infinity. -/
theorem escape :
    ∀ᶠ n in atTop, Tendsto (fun t : ℝ =>
      (∫ s in 0..w.length n, ((1+4*t) ^ (1/4 : ℝ) * w.position n s) *
        (1+4*t) ^ (1/4 : ℝ)) /
      (∫ _s in 0..w.length n, (1+4*t) ^ (1/4 : ℝ))) atTop atTop := by
  filter_upwards [w.centroid_unbounded.eventually_gt_atTop 0] with n hn
  exact dilation_escape (w.length_pos n) (w.position_int n) hn

end WaveData
end CentroidEscape.Analytic
#print axioms CentroidEscape.Analytic.WaveData.centroid_limit
#print axioms CentroidEscape.Analytic.WaveData.escape

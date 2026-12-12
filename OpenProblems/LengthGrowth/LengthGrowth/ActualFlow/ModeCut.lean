import LengthGrowth.ActualFlow.ModePair

/-! Spatial cutoffs approximating a bounded test function. No bounds
on their derivatives enter the weak time identity. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

open scoped ContDiff

def modeCut (n : ℕ) (v : ℝ → ℝ) (z : ℝ) :=
  (1-χ (n*z)) * (1-χ (n*(1-z))) * v z

theorem modeCut_smooth (n : ℕ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (modeCut n v) :=
  ((contDiff_const.sub (χ_smooth.comp (contDiff_const.mul contDiff_id))).mul
    (contDiff_const.sub (χ_smooth.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))))).mul hv

theorem modeCut_unit (n : ℕ) (hh : ∀ z, |v z| ≤ 1) (z : ℝ) :
    |modeCut n v z| ≤ 1 := by
  have h (x : ℝ) : |1-χ x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (χ_le_one _))]
    exact sub_le_self _ (χ_nonneg _)
  rw [modeCut,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hh z)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (h _)).trans (h _))

theorem modeCut_support (n : ℕ) (v : ℝ → ℝ) : tsupport (modeCut n v) ⊆ Ioo 0 1 := by
  have h : tsupport (modeCut n v) ⊆
      {z : ℝ | 11/20 ≤ n*z} ∩ {z : ℝ | 11/20 ≤ n*(1-z)} := by
    apply closure_minimal _ ((isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
      (isClosed_le continuous_const (continuous_const.mul (continuous_const.sub continuous_id))))
    intro z hz
    change modeCut n v z ≠ 0 at hz
    change (11/20 : ℝ) ≤ n*z ∧ (11/20 : ℝ) ≤ n*(1-z)
    constructor
    · exact le_of_not_gt fun e => hz (by simp [modeCut,χ_one e.le])
    · exact le_of_not_gt fun e => hz (by simp [modeCut,χ_one e.le])
  intro z hz
  have hy := h hz
  have h₁ := show 11/20 ≤ n*z from hy.1
  have h₂ := show 11/20 ≤ n*(1-z) from hy.2
  exact ⟨pos_of_mul_pos_right (by linarith : 0 < n*z) (by positivity),
    sub_pos.mp (pos_of_mul_pos_right (by linarith : 0 < n*(1-z)) (by positivity))⟩

theorem modeCut_lim (v : ℝ → ℝ) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    Tendsto (fun n : ℕ => modeCut n v z) atTop (𝓝 (v z)) := by
  have k {x : ℝ} (hx : 0 < x) : ∀ᶠ n : ℕ in atTop, 3/4 ≤ n*x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((3:ℝ)/4/x))] with n hn using (div_le_iff₀ hx).mp hn
  apply tendsto_const_nhds.congr'
  filter_upwards [k hz.1,k (sub_pos.mpr hz.2)] with n hn hm
  simp [modeCut,χ_zero hn,χ_zero hm]

theorem modePair_lim (hu : MemLp u 2 (endMeasure 1))
    (hv : ContDiff ℝ ∞ v) (hh : ∀ z, |v z| ≤ 1) :
    Tendsto (fun n => modePair u (modeCut n v)) atTop (𝓝 (modePair u v)) := by
  have hi := (hu.integrable (by norm_num : (1:ENNReal) ≤ 2)).norm
  have he : ∀ᵐ z ∂endMeasure 1, z ∈ Ioo 0 1 := by
    rw [endMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖u z‖)
  · exact Eventually.of_forall fun n => (hu.integrable_mul
      (read_mem (modeCut_smooth n hv).continuous 1)).aestronglyMeasurable
  · exact Eventually.of_forall fun n => Eventually.of_forall fun z => by
      rw [norm_mul,Real.norm_eq_abs (modeCut _ _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (modeCut_unit n hh z)
  · exact hi
  · filter_upwards [he] with z hz using tendsto_const_nhds.mul (modeCut_lim v hz)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.modePair_lim

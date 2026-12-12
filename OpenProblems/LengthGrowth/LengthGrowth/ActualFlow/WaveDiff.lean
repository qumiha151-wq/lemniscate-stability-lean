import LengthGrowth.ActualFlow.ArcSmall

/-! The oscillatory part is paid for by total variation in the
perturbations, not by the length of the interval. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Real

theorem wave_point {a b c u v p X Y Z : ℝ} (hb : |b| ≤ X) (hc : |c| ≤ Y)
    (hd : |b-c| ≤ Z) :
    |((1-p)*cosError a b - u*(cos (a+b)-cos a)) -
      ((1-p)*cosError a c - v*(cos (a+c)-cos a))| ≤
      |p-1| * ((X+Y)*Z) + |u-v| * X + |v| * Z := by
  have hx := (abs_nonneg _).trans hb
  have hy := (abs_nonneg _).trans hc
  have hz := (abs_nonneg _).trans hd
  have he : |cosError a b - cosError a c| ≤ (X+Y)*Z :=
    (cosError_diff a b c).trans (mul_le_mul (add_le_add hb hc) hd (abs_nonneg _) (by positivity))
  have hm : |cos (a+b)-cos a| ≤ X :=
    (abs_cos_sub_cos_le _ _).trans (by rwa [add_sub_cancel_left])
  have hn : |cos (a+b)-cos (a+c)| ≤ Z :=
    (abs_cos_sub_cos_le _ _).trans (by rwa [add_sub_add_left_eq_sub])
  rw [show (1-p)*cosError a b - u*(cos (a+b)-cos a) -
      ((1-p)*cosError a c - v*(cos (a+c)-cos a)) =
      (1-p)*(cosError a b - cosError a c) - (u-v)*(cos (a+b)-cos a) -
      v*(cos (a+b)-cos (a+c)) by ring]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · rw [abs_mul,abs_sub_comm (1:ℝ),abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

theorem phase_diff_bounds {R x : ℝ} (hR : 1 ≤ R) (hx : x ∈ Icc 0 R)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 R)
    (hg : IntervalIntegrable g volume 0 R) :
    |phase R f x| ≤ massNorm R f ∧ |phase R g x| ≤ massNorm R g ∧
    |phase R f x - phase R g x| ≤ massNorm R (f-g) := by
  refine ⟨phase_bound hR hf hx,phase_bound hR hg hx,?_⟩
  have hu : x ∈ uIcc 0 R := by rwa [uIcc_of_le (zero_le_one.trans hR)]
  rw [← phase_sub_integrable hf hg hu]
  exact phase_bound hR (hf.sub hg) hx


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.wave_point
#print axioms LengthGrowth.RotatingFront.Rows.Join.phase_diff_bounds

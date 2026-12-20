import SolitonClassification.Transverse.StressRay

/-! # The limiting unit vector at an arbitrary stress maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Trip

variable {L q c : ℝ} (p : Trip L q c)

theorem skew_at_peak (s : ℝ) (h : ‖p.z.x.S s‖ = p.profile.H) :
    skew (p.z.x.S s / (p.z.R : ℂ)^6) / (p.profile.H/p.z.R^6) =
      dist (p.z.x.S s / (p.profile.H : ℂ)) (-1) := by
  have r := p.z.pos
  have hp := p.profile.Hp
  have d : ‖p.z.x.S s / (p.z.R : ℂ)^6‖ = p.profile.H/p.z.R^6 := by
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r,h]
  rw [skew,d,dist_eq_norm]
  conv_lhs =>
    rhs
    rw [← abs_of_pos (div_pos hp (pow_pos r 6)), ← Real.norm_eq_abs, ← Complex.norm_real]
  rw [← norm_div]
  congr 1
  have r' : (p.z.R : ℂ) ≠ 0 := by exact_mod_cast r.ne'
  have hp' : (p.profile.H : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp
  ring

end Trip

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem peak_direction (s : ℕ → ℝ)
    (h : ∀ n, ‖(f.p n).z.x.S (s n)‖ = (f.p n).profile.H) :
    Tendsto (fun n => (f.p n).z.x.S (s n) / ((f.p n).profile.H : ℂ))
      atTop (𝓝 (-1)) := by
  have v := (f.vanishing_skew s).div f.peak_ratio top_pos.ne'
  rw [zero_div] at v
  rw [tendsto_iff_dist_tendsto_zero]
  exact v.congr fun n => (f.p n).skew_at_peak (s n) (h n)

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Trip.skew_at_peak
#print axioms ClosedSimilarity.Limits.Ray.Series.peak_direction

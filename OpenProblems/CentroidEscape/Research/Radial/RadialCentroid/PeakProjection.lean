import RadialCentroid.CentroidScale

/-! # The projected arclength centroid for any sequence of peak points -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

def direction (s : ℝ) : ℂ := p.z.x.S s / (p.profile.H : ℂ)

theorem direction_unit (s : ℝ) (h : ‖p.z.x.S s‖ = p.profile.H) :
    ‖direction p s‖ = 1 := by
  rw [direction,norm_div,h,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p.profile.Hp,div_self p.profile.Hp.ne']

theorem projection (e : ℂ) :
    inner ℝ (bar p) (Complex.I * e) = halfMean p * e.re := by
  change (Complex.I * e * conj (bar p)).re = _
  simp [bar_eq,mul_comm]

theorem projected_limit (s : ℕ → ℝ)
    (h : ∀ n, ‖(f.p n).z.x.S (s n)‖ = (f.p n).profile.H) :
    Tendsto (fun n => |inner ℝ (bar (f.p n)) (Complex.I * direction (f.p n) (s n))| /
      (f.p n).profile.A ^ (1/3 : ℝ)) atTop (𝓝 coefficient) := by
  have a : Tendsto (fun n => (direction (f.p n) (s n)).re) atTop (𝓝 (-1)) := by
    have k := (Complex.continuous_re.tendsto _).comp (f.peak_direction s h)
    rw [Complex.neg_re,Complex.one_re] at k
    exact k
  have v := ((mean_limit f).mul a).abs
  rw [mul_neg_one,abs_neg,abs_of_pos coefficient_pos] at v
  apply v.congr
  intro n
  rw [projection,div_mul_eq_mul_div,abs_div,abs_of_pos
    (Real.rpow_pos_of_pos (f.p n).profile.Ap (1/3 : ℝ))]

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.projection
#print axioms ClosedSimilarity.Limits.Ray.Centroid.projected_limit

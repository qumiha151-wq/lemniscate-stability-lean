import SolitonClassification.Limits.ForceWindow

/-! # Uniform lower bounds for the stress on any fixed relative neighborhood -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius

/-- The radius r here is the size of the load. Under unit generator
normalization it is the Euclidean distance to the similarity center. -/
theorem local_stress {θ ε : ℝ} (t : 0<θ) (e : 0<ε) :
    ∃ μ>0, ∃ R>0, ∀ (p : Profile) (x r : ℝ), p.loadAt x=r → R≤r →
      θ*r ≤ |p.c.force x| → ∃ y, |y-x|≤ε*r ∧ μ*r^2 < stress p.c y := by
  let q := Parameters.choose (min 1 (4/5*θ)) (by positivity) (min_le_left _ _)
  obtain ⟨μ,g,R,h,d⟩ := choose_scale q e
  refine ⟨μ,g,R,h,fun p x r i j k => ?_⟩
  obtain ⟨c,b⟩ := d r j
  by_contra! u
  have m := p.contact_test b i u
  have z : q.θ ≤ 4/5*θ := min_le_right _ _
  apply (m.trans_le z).not_ge
  rw [←b.normal]
  linarith [mul_le_mul_of_nonneg_left k (pow_pos b.pos 3).le]

theorem Profile.unit_radius (p : Profile) (n : p.a^2+p.b^2=1) (x : ℝ) :
    p.loadAt x=‖p.X x‖ := by
  have g : ‖p.D‖=1 := by
    have t : ‖p.D‖^2=1 := by rw [←Complex.normSq_eq_norm_sq,D,Complex.normSq_add_mul_I,n]
    nlinarith [norm_nonneg p.D]
  rw [loadAt,norm_mul,g,one_mul]

theorem local_stress_radius {θ ε : ℝ} (t : 0<θ) (e : 0<ε) :
    ∃ μ>0, ∃ R>0, ∀ (p : Profile), p.a^2+p.b^2=1 → ∀ x,
      R≤‖p.X x‖ → θ*‖p.X x‖ ≤ |p.c.force x| →
      ∃ y, |y-x|≤ε*‖p.X x‖ ∧ μ*‖p.X x‖^2 < stress p.c y := by
  obtain ⟨μ,g,R,h,d⟩ := local_stress t e
  exact ⟨μ,g,R,h,fun p n x => d p x _ (p.unit_radius n x)⟩

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.local_stress
#print axioms ClosedSimilarity.Limits.local_stress_radius

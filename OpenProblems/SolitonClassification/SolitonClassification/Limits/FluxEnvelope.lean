import SolitonClassification.Limits.ErrorEnvelope

/-! # Using the common compact set of physically scaled supports -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Physical
open Exponential.Orbit
variable {p : Exponential.Circuit} (g : p.slow.Chart)

theorem ceiling (p : Exponential.Circuit) (t : ℝ) : p.slow.w t≤1 := by
  rw [p.scaled_size,div_le_one p.Hp]
  exact p.peak _

theorem inside {L : ℝ} (i : Envelope p L) (t : ℝ) : (arc g).Inside t L :=
  ⟨i.x _ _,i.y _,g.live _,ceiling _ _,i.w _⟩

theorem speed_bound {L : ℝ} (i : Envelope p L) (t : ℝ) (g : p.slow.Chart) :
    |speed p true t|≤L := by
  have x := s_pos g t
  have j : p.slow.w t≤s p t := by nlinarith only [root_sq p t,ceiling p t,x]
  rw [speed,sign_true,one_div,abs_of_pos (inv_pos.mpr x)]
  exact (one_div_le_one_div_of_le (g.live t) j |>.trans
    (by simpa only [one_div] using i.w t) : 1/s p t ≤ L) |>.trans' (by rw [one_div])

theorem growth {δ : ℝ} (d : 0<δ) :
    ∃ K : ℝ, 0<K ∧ ∀ (p : Exponential.Circuit) (g : p.slow.Chart),
      δ≤p.minimumStress → 1≤p.H → ∀ t, ‖extra g t‖≤K*p.H^2*|p.b| := by
  obtain ⟨L,l,c⟩ := common_envelope d
  obtain ⟨M,m,f⟩ := Arc.force_limit l
  have a := zero_lt_one.trans_le l
  refine ⟨2*L*M,by positivity,fun p g j h t => ?_⟩
  obtain ⟨x,y⟩ := force_size t g
  have e := c p j
  have o : |p.H⁻¹|≤1 := (abs_of_pos (inv_pos.mpr p.Hp)).le.trans (inv_le_one_of_one_le₀ h)
  have k := f _ _ _ _ _ _ (inside g e t) o x y
  rw [extra,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (speed_bound e t g) (sq_nonneg _))
    k (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.inside
#print axioms ClosedSimilarity.Limits.Selected.Physical.speed_bound
#print axioms ClosedSimilarity.Limits.Selected.Physical.growth

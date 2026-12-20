import RadialCentroid.InitialTurning

/-! # An infinite sequence of inequivalent primitive one-turn flows with escaping arclength centroid -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray.Centroid

open CentroidEscape
variable {L q c : ℝ} (p : Trip L q c) (f : Series L q c)

open ShapeMoments.Shooting

theorem escape_norm (h : 0 < halfMean p) :
    Tendsto (fun t => ‖curveMean p.length (solution p t)‖) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (escapes p h)
  filter_upwards with t
  let v := curveMean p.length (solution p t)
  have e : curveCentroidX p.length (solution p t) = v 0 := rfl
  rw [e]
  exact (le_abs_self _).trans (by simpa using PiLp.norm_apply_le v 0)

/-- Formula (1) on an actual sequence. No hypothesis on the choice of peaks. -/
theorem diameter_moment :
    0 < coefficient ∧
    ∃ c : ℝ, 0 < c ∧ ∃ f : Series 1000 (1/10^13) c,
      f.Different ∧ (∀ n, PrimitiveOne (f.p n).profile) ∧
      Tendsto (fun n => (f.p n).profile.A) atTop atTop ∧
      (∃ s : ℕ → ℝ, ∀ n, ‖(f.p n).z.x.S (s n)‖ = (f.p n).profile.H) ∧
      ∀ s : ℕ → ℝ, (∀ n, ‖(f.p n).z.x.S (s n)‖ = (f.p n).profile.H) →
        Tendsto (fun n => |inner ℝ (bar (f.p n)) (Complex.I * direction (f.p n) (s n))| /
          (f.p n).profile.A ^ (1/3 : ℝ)) atTop (𝓝 coefficient) := by
  obtain ⟨c,d,f,u,v,a,_⟩ := diameter_family
  exact ⟨coefficient_pos,c,d,f,u,v,a,
    ⟨fun n => (f.p n).profile.o,fun n => (f.p n).peak_eq.symm⟩,projected_limit f⟩

/-- Each member escapes in time, and the initial distances also diverge along the family. -/
theorem radial_centroid :
    ∃ (P b : ℕ → ℝ) (x : ℕ → ℝ → ℝ → Plane),
      Pairwise (fun m n => ¬ Related (trace (x m 0)) (trace (x n 0))) ∧
      Tendsto b atTop atTop ∧
      ∀ n, globalFEF (P n) (x n) ∧ oneTurn (P n) (x n 0) ∧
        (∀ l, 0 < l → Function.Periodic (x n 0) l → P n ≤ l) ∧
        0 < b n ∧
        (∀ t, 0 ≤ t → curveMean (P n) (x n t) =
          planePair ((1+4*t)^(1/4:ℝ) * b n) 0) ∧
        Tendsto (fun t => curveCentroidX (P n) (x n t)) atTop atTop ∧
        Tendsto (fun t => ‖curveMean (P n) (x n t)‖) atTop atTop := by
  obtain ⟨c,_,f,h,_⟩ := diameter_family
  obtain ⟨N,i⟩ := eventually_atTop.1 ((unbounded f).eventually (eventually_gt_atTop 0))
  let g := fun n => f.p (n+N)
  refine ⟨fun n => (g n).length, fun n => halfMean (g n), fun n => solution (g n),
    ?_,(unbounded f).comp (tendsto_add_atTop_nat N),?_⟩
  · intro m n e
    exact distinct f h (show m+N ≠ n+N from fun r => e (Nat.add_right_cancel r))
  intro n
  have j : 0 < halfMean (g n) := i _ (Nat.le_add_left N n)
  exact ⟨flow_law _,turning _,least_period _,j,fun _ ht => vector_law _ ht,
    escapes _ j,escape_norm _ j⟩

end Ray.Centroid

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Centroid.escape_norm
#print axioms ClosedSimilarity.Limits.Ray.Centroid.diameter_moment
#print axioms ClosedSimilarity.Limits.Ray.Centroid.radial_centroid

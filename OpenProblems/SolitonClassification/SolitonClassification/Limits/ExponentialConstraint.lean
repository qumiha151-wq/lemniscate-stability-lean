import SolitonClassification.Limits.ExponentialError

/-! # The normalized physical residual is exponentially small on every closing support -/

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

theorem integral_exp {δ : ℝ} (d : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (p : Exponential.Circuit) (g : p.slow.Chart),
      δ≤p.minimumStress → 1≤p.H → ∀ u, p.SupportLap u → ∀ n : ℤ, turn p u=n*π →
        ‖∫ t in (0:ℝ)..u, main g t‖≤C*Real.exp (-c*p.H)*u := by
  obtain ⟨c,C,i,j,e⟩ := extra_exp d
  refine ⟨c,C,i,j,fun p g h k u l n r => ?_⟩
  rw [cancellation g l r,norm_neg]
  simpa only [sub_zero,abs_of_pos l.positive] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=u)
      (f:=extra g) (fun t _ => e p g h k t))

theorem per_unit {δ : ℝ} (d : 0<δ) :
    ∃ R c C : ℝ, 0<c ∧ 0<C ∧ ∀ (p : Exponential.Circuit),
      δ≤p.minimumStress → R≤p.H → Nonempty p.slow.Chart ∧
      ∀ (g : p.slow.Chart) u, p.SupportLap u → ∀ n : ℤ, turn p u=n*π →
        ‖∫ t in (0:ℝ)..u, main g t‖/u≤C*Real.exp (-c*p.H) := by
  obtain ⟨c,C,i,j,e⟩ := integral_exp d
  obtain ⟨R,s⟩ := Exponential.Circuit.high_chart d
  exact ⟨max R 1,c,C,i,j,fun p h k => ⟨s p (le_of_max_le_left k) h,
    fun g u l n r => (div_le_iff₀ l.positive).mpr (e p g h (le_of_max_le_right k) u l n r)⟩⟩

end Physical

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Physical.integral_exp
#print axioms ClosedSimilarity.Limits.Selected.Physical.per_unit

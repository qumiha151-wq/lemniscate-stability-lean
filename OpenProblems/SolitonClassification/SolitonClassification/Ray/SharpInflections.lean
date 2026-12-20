import SolitonClassification.Ray.CentreMass

/-! # Attainment of the sharp inflection constant at turning number one -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem counts (Z : ℕ → Set ℝ)
    (i : ∀ n, crossings (f.p n).profile.c.k ⊆ Z n)
    (j : ∀ n, Z n ⊆ {s|(f.p n).profile.c.k s=0}) :
    Tendsto (fun n => (((f.p n).periodSet (Z n)).ncard:ℝ)/(f.p n).profile.H)
      atTop (𝓝 kappaStar) := by
  have b := (f.counts_mass Z i j).div f.peak_ratio top_pos.ne'
  rw [mass_in_stress_units] at b
  apply b.congr
  intro n
  exact div_div_div_cancel_right₀ (pow_ne_zero 6 (f.p n).z.pos.ne') _ _

theorem sharp : Tendsto (fun n => (f.p n).profile.periodInflections)
    atTop (𝓝 kappaStar) :=
  f.counts (fun n => crossings (f.p n).profile.c.k) (fun _ => Subset.rfl) (fun _ _ h => h.1)

theorem distinct_roots : Tendsto (fun n => (f.p n).profile.distinct 0 (f.p n).profile.length)
    atTop (𝓝 kappaStar) :=
  f.counts (fun n => {s|(f.p n).profile.c.k s=0}) (fun _ _ h => h.1) (fun _ => Subset.rfl)

theorem many_inflections : Tendsto (fun n => (f.p n).N₀) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (f.sharp.pos_mul_atTop kappa_pos f.large_H).congr fun n => ?_
  rw [Trip.normalized,div_mul_cancel₀ _ (f.p n).profile.Hp.ne']

theorem sharp_ratio :
    Tendsto (fun n => ((f.p n).N₀ : ℝ)/(f.p n).profile.A^2) atTop (𝓝 (√(3*π/8))) := by
  simp_rw [Profile.A_sq]
  exact f.sharp

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Series.sharp_ratio
#print axioms ClosedSimilarity.Limits.Ray.Series.distinct_roots
#print axioms ClosedSimilarity.Limits.Ray.Series.many_inflections

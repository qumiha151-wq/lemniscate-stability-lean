import SolitonClassification.Ray.PrimitiveExpanders

/-! # Sequences of matched curves escape every bounded shooting scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Series (L q c : ℝ) where
  p : ℕ → Trip L q c
  grows : Tendsto (fun n => (p n).n) atTop atTop

theorem series_exists {q : ℝ} (p : 0 < q) (s : q ≤ 1/10^13) :
    ∃ c : ℝ, 0 < c ∧ Nonempty (Series 1000 q c) := by
  obtain ⟨c,h,g⟩ := trips p s
  obtain ⟨N,b⟩ := eventually_atTop.1 g
  have a (n : ℕ) := b (n+N) (Nat.le_add_left _ _)
  refine ⟨c,h,⟨fun n => (a n).choose,?_⟩⟩
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop k] with n i
  rw [(a n).choose_spec]
  omega

namespace Series

variable {L q c : ℝ} (f : Series L q c)

theorem scale : Tendsto (fun n => (f.p n).z.R) atTop atTop := by
  have b : Tendsto (fun n => ((f.p n).n : ℝ)*cycle) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp f.grows).atTop_mul_const cycle_pos
  refine tendsto_atTop.2 fun H => ?_
  filter_upwards [b.eventually (eventually_ge_atTop (H^6 * upperMass))] with n h
  by_contra! v
  have e := (f.p n).range.2
  rw [Run.phaseScale,(f.p n).cycle_eq,add_sub_cancel_left] at e
  have z := (f.p n).z.pos
  have a := (div_lt_iff₀ (by positivity : 0 < (f.p n).z.R^6)).mp e
  have m : 0 < upperMass := lower_pos.trans ((f.p n).range.1.trans (f.p n).range.2)
  rw [mul_comm upperMass] at a
  exact (not_lt.mpr h) (a.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ z.le v.le _) m.le))

end Series

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.series_exists
#print axioms ClosedSimilarity.Limits.Ray.Series.scale

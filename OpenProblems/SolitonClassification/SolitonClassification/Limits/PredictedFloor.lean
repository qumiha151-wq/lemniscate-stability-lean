import SolitonClassification.Limits.LowerMoment

/-! # Five simultaneous lower estimates for every choice of the initial point -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

structure Profile.HalfBound (p : Profile) (u ε : ℝ) : Prop where
  length : halfLength p.observedRatio-ε<u
  bending : ∀ x, halfBending p.observedRatio-ε<p.arcBending x (x+u)/p.A^3
  changes : ∀ x, halfCount p.observedRatio-ε<p.inflections x (x+u)
  zeros : ∀ x, halfCount p.observedRatio-ε<p.distinct x (x+u)
  absolute : ∀ x, π*halfCount p.observedRatio-ε<p.absolute x (x+u)

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem support_bounds {r ε : ℝ} (i : 0<ε)
    (v : Tendsto (fun n => (p n).observedRatio) atTop (𝓝 r))
    {u : ℕ → ℝ} (b : ∀ n, (p n).SupportLap (u n)) (j : ∀ n, ¬(p n).TwoRoots) :
    ∀ᶠ n in atTop, (p n).HalfBound (u n) ε := by
  have e := ge_of_tendsto v (Eventually.of_forall fun n => (p n).observed_range.1)
  obtain ⟨w,k,m⟩ := half_mono e (a.least_ratio v)
  obtain ⟨d,g,c⟩ := half_cont v
  obtain ⟨s,t,z,_⟩ := (Profile.full_trace a).contains_half
  obtain ⟨l,h,pb⟩ := a.half_limits z b j
  filter_upwards [a.high.eventually (eventually_ge_atTop 1),
    lower_of_limits i w d l,lower_of_limits i k g h.changes,
    lower_of_limits i k g h.zeros,lower_of_limits i m c pb,
    lower_of_limits i (mul_le_mul_of_nonneg_left k pi_pos.le) (g.const_mul π) h.absolute]
    with n hi e₁ e₂ e₃ e₄ e₅
  have y := min_le_right t (s+u n)
  have o := le_min z.inc.le (le_add_of_nonneg_right (b n).positive.le)
  exact ⟨e₁.trans_le (sub_le_iff_le_add'.mpr y),
    fun x => e₄.trans_le ((p n).subenergy (b n) o y x),
    fun x => e₂.trans_le ((p n).subinflections hi (b n) y x),
    fun x => e₃.trans_le ((p n).subzeros hi (b n) y x),
    fun x => e₅.trans_le ((p n).subabsolute (b n) o y x)⟩

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.support_bounds

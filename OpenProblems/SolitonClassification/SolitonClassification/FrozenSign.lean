import SolitonClassification.FrozenOpposite
import SolitonClassification.FrozenStrip
import SolitonClassification.FrozenDrift
import SolitonClassification.FrozenBarrier
import SolitonClassification.FrozenGrowth
import SolitonClassification.FrozenError

/-! From the first half-turn bounds to a strictly negative outgoing limit.
No interval integration or assumption on the sign of a far-field impact. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ClosedSimilarity.FrozenStress.Orbit
variable (z : Orbit)

theorem q0_persists {s t : ℝ} (st : s ≤ t) (big : 4/3 ≤ z.h s) (start : 0.5 ≤ z.q0 s) :
    (0.1 + 0.8/z.h t)^2 ≤ z.q0 t ∧ 0.01 ≤ z.q0 t := by
  have up (x : ℝ) (hx : x ∈ Icc s t) : 4/3 ≤ z.h x :=
    big.trans (neg_le_neg (z.radial_antitone hx.1))
  apply frozen_barrier st up (fun x _ => (z.h_hasDerivAt x).differentiableAt)
    (fun x _ => by rw [(z.h_hasDerivAt x).deriv]; exact sq_nonneg _)
    (fun x hx => (z.q0_hasDerivAt x (by linarith only [up x hx])).differentiableAt) start
  intro x hx lo hi
  obtain ⟨p,e⟩ := z.q0_strip x (up x hx) (z.D_bound x) lo hi
  exact z.q0_drift x (up x hx) lo p e

/-- The section data are exactly the single-turn angle estimates, with
the upper bound on the radial stress rounded outwards. -/
theorem negative_scattering (s : ℝ) (big : 4/3 ≤ z.h s) (cap : z.h s ≤ 1.64)
    (bb : z.B s ≤ -0.6) (f : z.f s = 0) (g : z.g s = -1) (k : 0 ≤ z.k s) :
    ∃ C : ℝ, C ≤ -1/100 ∧ Tendsto z.rawI atTop (𝓝 C) ∧
      Tendsto z.h atTop atTop ∧ Tendsto z.amplitude atTop atTop ∧
      Tendsto z.along atTop (𝓝 (-1)) ∧ Tendsto z.across atTop (𝓝 0) := by
  have start := z.q0_at_opposite s big cap bb f g k
  obtain ⟨S,e⟩ := z.escape_eleven (s:=s) (by linarith only [big])
  obtain ⟨C,hi,hh,ha,he,ht⟩ := z.unstable_convergence e
  refine ⟨C,?_,hi,hh,ha,he,ht⟩
  have bound : 0.01 ≤ -C := by
    apply ge_of_tendsto (z.q0_tendsto hi hh ha he)
    filter_upwards [eventually_ge_atTop s] with x hx
    exact (z.q0_persists hx big start).2
  linarith only [bound]

end ClosedSimilarity.FrozenStress.Orbit
#print axioms ClosedSimilarity.FrozenStress.Orbit.negative_scattering

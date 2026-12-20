import SolitonClassification.Ray.ConeForms

/-! # Control of the full support state from the growing coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Jet

def Within (z : Jet) := z.W ≤ (1/10^9)^2

theorem Within.local_at {z : Jet} {r : ℝ} (h : z.Within) (p : 1000 ≤ r) : z.Local (slow r) := by
  have q : 0 < r := by linarith
  refine ⟨h,by unfold slow; positivity,?_⟩
  unfold slow
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) p 4]

theorem I_monotone {x : Shot} {a b : ℝ} (p : 1000 ≤ a) (ab : a ≤ b)
    (h : ∀ r ∈ Icc a b, (x.jet r).Within) : (x.jet a).I ≤ (x.jet b).I := by
  apply rises (f := fun r => (x.jet r).I) ab
  intro r hr
  have g := p.trans hr.1
  have q : 0 < r := by linarith
  have k := x.motion q
  have l := (h r hr).local_at g
  have n : 0 ≤ (x.jet r).growth (slow r) - (x.jet r).decay (slow r) -
      (x.jet r).drift (slow r) :=
    le_trans (by linarith only [(x.jet r).E0]) l.I_rate
  refine ⟨_,(k.dA.sub k.dZ).sub k.dD,?_⟩
  rw [← mul_sub,← mul_sub]
  exact mul_nonneg (by unfold rate; positivity) n

theorem full_bound {x : Shot} {a b : ℝ} (p : 1000 ≤ a) (ab : a ≤ b)
    (h : ∀ r ∈ Icc a b, (x.jet r).Within) : (x.jet b).W ≤ (x.jet a).W + 2*(x.jet b).A := by
  linarith only [I_monotone p ab h,(x.jet a).account,(x.jet b).account,(x.jet a).A0]

end Jet

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Jet.full_bound

import SolitonClassification.Limits.OrbitPowers

/-! # Product rule for the weighted observable with all six indices free -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

namespace Orbit
variable {p : Circuit} (g : p.slow.Chart)

def transport (o : Bool) (n i j k : ℕ) (f h : Wave) :=
  (frame g).act (frame g).drift n i j k f h+
  rot p o • (frame g).act (frame g).spin n i j k f h

theorem observable_d (o : Bool) (n i j k : ℕ) (f h : Wave)
    (a : ∀ x, HasDerivAt (atPhase f) (atPhase h x) x) (t : ℝ) :
    D p o t (observable g o n i j k f)
      (weight p n t*(p.slow.rate*p.slow.w t*read g o t ((frame g).atom i j k h) +
        read g o t (transport g o n i j k f h))) := by
  unfold observable
  simp only [read_atom]
  apply ((weight_d g n o t).mul (((((X_d g o t).power i).mul
    ((energy_d g o t).power j)).mul ((Y_d g o t).power k)).mul
    ((angle_d g o t).chain (a _)))).change
  simp only [transport,Frame.act,Frame.drift,Frame.spin,map_add,map_smul,map_mul,
    smul_eq_mul,read_atom,map_zero,zero_mul,mul_zero,zero_add]
  ring

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.observable_d

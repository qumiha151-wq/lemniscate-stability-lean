import SolitonClassification.Limits.PeriodicIntegral

/-! # Transport at order n and the fast derivative at order n minus one -/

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

theorem combined (o : Bool) (n i j k : ℕ) (f h : Wave)
    (a : ∀ x, HasDerivAt (atPhase f) (atPhase h x) x) :
    p.slow.rate*Q g o n (level p*(frame g).atom i j k h)+
    Q g o n ((frame g).act (frame g).drift n i j k f h)+
    rot p o*Q g o n ((frame g).act (frame g).spin n i j k f h)=0 := by
  have t := vanishing g o n
    (p.slow.rate • (level p*(frame g).atom i j k h)+transport g o n i j k f h)
    (observable_period g o n i j k f p.lap) (fun t => by
      apply (observable_d g o n i j k f h a t).change
      rw [map_add,map_smul,map_mul,smul_eq_mul,read_level,mul_assoc p.slow.rate])
  rw [transport,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,←add_assoc] at t
  exact t

theorem slow (o : Bool) (n j k : ℕ) :
    Q g o n ((frame g).act (frame g).drift n 0 j k 1 0)+
    rot p o*Q g o n ((frame g).act (frame g).spin n 0 j k 1 0)=0 := by
  have h := combined g o n 0 j k 1 0 (fun t => hasDerivAt_const _ _)
  rw [show (frame g).atom 0 j k 0=0 by simp [Frame.atom],
    mul_zero,map_zero,mul_zero,zero_add] at h
  exact h

theorem fast (o : Bool) (n i j k : ℕ) (f : Wave) :
    p.slow.rate*center (Q g o n) ((frame g).atom i j k f)+
    Q g o (n+1) ((frame g).act (frame g).drift (n+1) i j k (invert f) (variation f))+
    rot p o*Q g o (n+1) ((frame g).act (frame g).spin (n+1) i j k (invert f) (variation f))=0 := by
  have h := combined g o (n+1) i j k _ _ (variation_d f)
  rw [lower] at h
  rw [Frame.centered]
  exact h

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.combined
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.slow
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.fast

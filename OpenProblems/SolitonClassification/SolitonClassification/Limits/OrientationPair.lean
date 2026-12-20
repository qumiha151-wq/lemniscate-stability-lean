import SolitonClassification.Limits.OrbitBalances

/-! # Pair the two orientations before estimating any remainder -/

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

def T (n : ℕ) : Reading := Q g true n-Q g false n
def B (n : ℕ) : Reading := p.b • (Q g true n+Q g false n)

theorem T_eq (n : ℕ) (F : Test) : T g n F=Q g true n F-Q g false n F := rfl
theorem B_eq (n : ℕ) (F : Test) :
    B g n F=p.b*(Q g true n F+Q g false n F) := rfl

theorem T_center (n : ℕ) (F : Test) :
    center (T g n) F=center (Q g true n) F-center (Q g false n) F := by
  simp only [center_apply,T_eq];ring

theorem B_center (n : ℕ) (F : Test) :
    center (B g n) F=p.b*(center (Q g true n) F+center (Q g false n) F) := by
  simp only [center_apply,B_eq];ring

theorem phase_only (o : Bool) :
    p.slow.rate*center (Q g o 0) U+
      Q g o 1 ((frame g).act (frame g).drift 1 0 0 0 (invert (mW^2)) (variation (mW^2)))=0 := by
  have h := fast g o 0 0 0 0 (mW^2)
  have e : ∀ f h, (frame g).act (frame g).spin 1 0 0 0 f h=0 := by
    intro f h
    simp [Frame.act,Frame.spin]
  rw [show (frame g).atom 0 0 0 (mW^2)=U by simp [Frame.atom,U],e,map_zero,mul_zero,add_zero] at h
  exact h

def laws : Laws (frame g) p.slow.rate p.b where
  T := T g
  B := B g
  rp := p.slow.rate_pos
  mass := by rw [B_eq,Q_one,Q_one];ring
  even n j k := by rw [T_eq,Q_even,sub_self]
  log := by rw [T_eq,logarithm,logarithm,sub_self]
  slow n j k := by
    have a := slow g true n j k
    have c := slow g false n j k
    rw [T_eq,B_eq]
    simp only [rot,sign_true,sign_false,one_mul,neg_one_mul] at a c
    linear_combination a-c
  fast n i j k f := by
    have a := fast g true n i j k f
    have c := fast g false n i j k f
    rw [T_center,T_eq,B_eq]
    simp only [rot,sign_true,sign_false,one_mul,neg_one_mul] at a c
    linear_combination a-c
  first := by
    rw [B_center,B_eq]
    linear_combination p.b*phase_only g true+p.b*phase_only g false

end Orbit

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Orbit.T_center
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.phase_only
#print axioms ClosedSimilarity.Limits.Exponential.Orbit.laws

import SolitonClassification.Limits.UniformPrimitive

/-! # Periodic balance laws for a pair of signed orbit integrals -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

/-- The first reading takes a difference of the two orientations.
The second weights each orientation by its signed rotation coefficient.
The weight of order n in both readings is √w / wⁿ. -/
structure Laws (d : Frame) (r b : ℝ) where
  T : ℕ → Reading
  B : ℕ → Reading
  rp : 0<r
  mass : B 0 1=2*b
  even : ∀ n j k, T n (d.atom 0 j k 1)=0
  log : T 1 d.W=0
  slow : ∀ n j k, T n (d.act d.drift n 0 j k 1 0)+
    B n (d.act d.spin n 0 j k 1 0)=0
  fast : ∀ n i j k f,
    r*center (T n) (d.atom i j k f)+
    T (n+1) (d.act d.drift (n+1) i j k (invert f) (variation f))+
    B (n+1) (d.act d.spin (n+1) i j k (invert f) (variation f))=0
  first : r*center (B 0) U+
    B 1 (d.act d.drift 1 0 0 0 (invert (mW^2)) (variation (mW^2)))=0

namespace Laws
variable {d : Frame} {r b : ℝ} (s : Laws d r b)

def Raw (n : ℕ) (M : ℝ) := d.Dom (s.T n) (6*n+3) M
def Osc (n : ℕ) (D : ℝ) := d.Dom (center (s.T n)) (6*n+6) D
def Tilt (n : ℕ) (V : ℝ) := d.Dom (s.B n) (6*n+6) V

structure Bounded (J : ℝ) : Prop where
  large : 1≤J
  raw : ∀ n, s.Raw n (J^(n+1))
  tilt : ∀ n, s.Tilt n (J^(n+1)*|b|)

theorem base : center (s.T 0) (d.act d.drift 0 0 0 1 1 0)+
    center (s.B 0) U+γ*(2*b)=0 := by
  rw [center_apply,center_apply,d.mean_start,map_zero,sub_zero,f_U,map_smul,smul_eq_mul,s.mass]
  have i := s.slow 0 0 1
  rw [d.spin_start] at i
  linarith only [i]

end Laws

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Laws.base

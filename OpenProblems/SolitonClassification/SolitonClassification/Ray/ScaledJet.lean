import SolitonClassification.Ray.NormalFaces

/-! # Cyclic form of the radial equation after the substitution s = r³ -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

structure Jet where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Shot.jet (x : Shot) (r : ℝ) : Jet :=
  ⟨x.k (r^3)/r, x.v (r^3)/r^2, x.F (r^3)/r^3, x.G (r^3)/r^3 - 1⟩

def rate (r : ℝ) := 3*r^3
def slow (r : ℝ) := 1/r^4

namespace Jet

/-- The first three coordinates cycle a → c → b → a, up to errors. -/
def e (z : Jet) (δ : ℝ) := -δ*z.a/3
def f (z : Jet) (δ : ℝ) := -z.a^3/2 - 2*δ*z.b/3
def g (z : Jet) (δ : ℝ) := z.d*z.a - δ*z.c
def h (z : Jet) (δ : ℝ) := -δ*z.d - z.a*z.c

structure Motion (y : ℝ → Jet) (r : ℝ) : Prop where
  da : HasDerivAt (fun t => (y t).a) (rate r * ((y r).b + (y r).e (slow r))) r
  db : HasDerivAt (fun t => (y t).b) (rate r * ((y r).c + (y r).f (slow r))) r
  dc : HasDerivAt (fun t => (y t).c) (rate r * ((y r).a + (y r).g (slow r))) r
  dd : HasDerivAt (fun t => (y t).d) (rate r * (y r).h (slow r)) r

end Jet

theorem Shot.motion (x : Shot) {r : ℝ} (p : 0 < r) : Jet.Motion x.jet r := by
  have t := hasDerivAt_id' r
  have k : HasDerivAt (fun t : ℝ => t^3) (3*r^2) r := by simpa [Pi.pow_def] using t.pow 3
  constructor
  · convert ((x.dk _).comp r k).div t p.ne' using 1 <;> try rfl
    simp [jet,Jet.e,rate,slow]
    field_simp
    ring
  · convert ((x.dv _).comp r k).div (t.pow 2) (by exact pow_ne_zero 2 p.ne') using 1 <;> try rfl
    simp [jet,Jet.f,rate,slow]
    field_simp
    ring
  · convert ((x.dF _).comp r k).div k (pow_ne_zero 3 p.ne') using 1 <;> try rfl
    simp [jet,Jet.g,rate,slow]
    field_simp
    ring
  · convert (((x.dG _).comp r k).div k (pow_ne_zero 3 p.ne')).sub_const 1 using 1 <;> try rfl
    simp [jet,Jet.h,rate,slow]
    field_simp
    ring

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.motion

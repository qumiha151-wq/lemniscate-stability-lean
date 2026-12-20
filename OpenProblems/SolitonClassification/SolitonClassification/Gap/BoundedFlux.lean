import SolitonClassification.Gap.DifferentiatedMoment

/-! # Remove negative stress powers before taking any limit. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

def source (b : Cubic) (r x y : ℝ) : ℂ :=
  ↑(x*(r^2*b.A+b.B*x^2+b.C*y^2) : ℝ)+
  ↑(y*(r^2*b.P+b.R*x^2+b.S*y^2) : ℝ)*Complex.I

def coord (x y : ℝ) := (x:ℂ)+(y:ℂ)*Complex.I

theorem source_at (b : Cubic) (r x y : ℝ) :
    source b r (r*x) (r*y)=(r:ℂ)^3*coord (b.re x y) (b.im x y) := by
  unfold source coord Cubic.re Cubic.im
  push_cast
  ring

theorem source_zero (b : Cubic) (x y : ℝ) :
    conj (coord x y^2)*source b 0 x y=top b x y := by
  unfold source coord top topR topI
  rw [map_pow,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,Complex.conj_ofReal]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,pow_two,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im] <;> ring

def normalizedFlux (b : Cubic) (q j r x y : ℝ) (z : ℂ) :=
  (q:ℂ)^3/j*(conj z*source b r x y)

theorem normalized_identity (b : Cubic) {k r q x y : ℝ} {z : ℂ}
    (w : k≠0) (u : y=k*q) (v : r*q=0)
    (a : x^2+y^2+3*γ*r^2=k^2)
    (e : r=0 → z=coord x y^2) :
    normalizedFlux b q k r x y z=
      action b k (q*x) (q*y) (driftX k (q*y)) (driftY (q*x))-defect b k := by
  rcases mul_eq_zero.mp v with i|i
  · subst r
    have f : x^2+y^2=k^2 := by simpa using a
    have h : (q*x)^2+(q*y)^2=k*(q*y) := by
      rw [mul_pow,mul_pow,←mul_add,f,u]
      ring
    rw [normalizedFlux,e rfl,source_zero,polar_residue b w u h]
  · simp [i,normalizedFlux,through_zero]

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.source_zero
#print axioms ClosedSimilarity.Limits.Selected.Gap.normalized_identity

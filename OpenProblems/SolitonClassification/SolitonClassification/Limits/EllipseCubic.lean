import SolitonClassification.Limits.AngleIntegrals

/-! # Express the rotated cubic by two real polynomials -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

structure Cubic where
  A : ℝ
  B : ℝ
  C : ℝ
  P : ℝ
  R : ℝ
  S : ℝ

namespace Cubic
variable (b : Cubic)

def re (x y : ℝ) := x*(b.A+b.B*x^2+b.C*y^2)
def im (x y : ℝ) := y*(b.P+b.R*x^2+b.S*y^2)

def sine (a d : ℝ) : Quartic :=
  let E := b.A+b.B*a^2+b.C*d^2
  let F := b.P+b.R*a^2+b.S*d^2
  let L := -2*b.C*a*d
  let M := -2*b.S*a*d
  let N := (b.C-b.B)*a^2
  let T := (b.S-b.R)*a^2
  ⟨d*F,a*(E-F)+d*M,a*(L-M)+d*T,a*(N-T),0⟩

def cosine (a d : ℝ) : Quartic :=
  let E := b.A+b.B*a^2+b.C*d^2
  let F := b.P+b.R*a^2+b.S*d^2
  let L := -2*b.C*a*d
  let M := -2*b.S*a*d
  let N := (b.C-b.B)*a^2
  let T := (b.S-b.R)*a^2
  ⟨a*E,a*L-d*F,a*(N-E+F)-d*M,a*(M-L)-d*T,a*(T-N)⟩

theorem real_polynomial (a d s z : ℝ) (i : s^2+z^2=1) :
    z*b.re (a*s) (a*z-d)-s*b.im (a*s) (a*z-d)=s*(b.sine a d).eval z := by
  simp only [re,im,sine,Quartic.eval,mul_pow,show s^2=1-z^2 by linarith only [i]]
  ring

theorem imag_polynomial (a d s z : ℝ) (i : s^2+z^2=1) :
    s*b.re (a*s) (a*z-d)+z*b.im (a*s) (a*z-d)=(b.cosine a d).eval z := by
  simp only [re,im,cosine,Quartic.eval,mul_pow,show s^2=1-z^2 by linarith only [i]]
  linear_combination a*(b.A+b.B*a^2*(1-z^2)+b.C*(a*z-d)^2)*i

theorem coefficient (a d c : ℝ) (i : d^2=c+a^2) :
    (b.cosine a d).value=a*((b.A+b.P+c*(b.C+3*b.S))/2+
      (3*b.B+5*b.C+b.R+15*b.S)/8*a^2) := by
  simp only [cosine,Quartic.value]
  linear_combination a*(b.C+3*b.S)/2*i

end Cubic

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Cubic.real_polynomial
#print axioms ClosedSimilarity.Limits.Selected.Cubic.imag_polynomial
#print axioms ClosedSimilarity.Limits.Selected.Cubic.coefficient

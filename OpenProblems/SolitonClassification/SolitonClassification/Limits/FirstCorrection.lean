import SolitonClassification.Limits.ResidualMean

/-! # A linear first correction integrates the derivative of the complex quadratic -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

def f₀ (x y : ℝ) := 3*γ+x^2-y^2
def g₀ (x y : ℝ) := 2*x*y

def A := γ • G-(2:ℝ) • r
def B := γ • (U*u)-(2:ℝ) • U
def C := (2:ℝ) • U+(2*γ) • (U*u)
def E := (-2:ℝ) • r-(2*γ) • G

def f₁ (x y : ℝ) := x • A+y • B
def g₁ (x y : ℝ) := x • C+y • E

def leadingRe (x y : ℝ) :=
  (-3*γ) • W x y+(2*x) • u+(2*y) • vW

def leadingIm (x y : ℝ) :=
  (-6*γ) • R x y+(2*y) • u-(2*x) • vW

theorem f₁_d (x y : ℝ) : Diff (f₁ x y) (-leadingRe x y) := by
  apply ((((G_d.scale γ).sub (r_d.scale 2)).scale x).add
    (((Uu_d.scale γ).sub (U_d.scale 2)).scale y)).replace
  apply wave_ext
  intro t
  simp only [leadingRe,W,L,at_sub,at_add,at_neg,at_scale,at_mul,at_1,at_pow]
  linear_combination -3*γ*x*oval_wave t

theorem g₁_d (x y : ℝ) : Diff (g₁ x y) (-leadingIm x y) := by
  apply ((((U_d.scale 2).add (Uu_d.scale (2*γ))).scale x).add
    (((r_d.scale (-2)).sub (G_d.scale (2*γ))).scale y)).replace
  apply wave_ext
  intro t
  simp only [leadingIm,R,L,at_sub,at_add,at_neg,at_scale,at_mul,at_1,at_pow]
  ring

theorem f₁_mean (x y : ℝ) : avg (f₁ x y)=0 ∧ avg (g₁ x y)=0 := by
  have a := odd_zero reflect_G
  have b := flip_zero flip_U
  have c : avg (U*u)=0 := flip_zero (by rw [map_mul,flip_U,flip_u,neg_mul])
  simp [f₁,g₁,A,B,C,E,a,b,c,r_mean]

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.f₁_d
#print axioms ClosedSimilarity.Limits.Selected.g₁_d
#print axioms ClosedSimilarity.Limits.Selected.f₁_mean

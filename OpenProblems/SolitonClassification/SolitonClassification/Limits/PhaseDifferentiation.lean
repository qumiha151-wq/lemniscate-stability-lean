import SolitonClassification.Limits.CubicEvaluation

/-! # A calculus of oscillator waves in the normalized phase -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

namespace Diff
variable {f g a b : Wave}

theorem add (x : Diff f a) (y : Diff g b) : Diff (f+g) (a+b) := by
  intro t
  change HasDerivAt (atPhase f+atPhase g) (√2*(atPhase a t+atPhase b t)) t
  rw [mul_add];exact (x t).add (y t)

theorem sub (x : Diff f a) (y : Diff g b) : Diff (f-g) (a-b) := by
  intro t
  change HasDerivAt (atPhase f-atPhase g) (√2*(atPhase a t-atPhase b t)) t
  rw [mul_sub];exact (x t).sub (y t)

theorem neg (x : Diff f a) : Diff (-f) (-a) := by
  intro t
  change HasDerivAt (-atPhase f) (√2* -atPhase a t) t
  rw [mul_neg];exact (x t).neg

theorem scale (x : Diff f a) (s : ℝ) : Diff (s • f) (s • a) := by
  intro t
  change HasDerivAt (fun v => s*atPhase f v) (√2*(s*atPhase a t)) t
  rw [mul_left_comm]
  exact (x t).const_mul s

theorem replace (x : Diff f a) (h : a=b) : Diff f b := h ▸ x

end Diff

theorem Uu_d : Diff (U*u) ((3:ℝ) • (u*vW)) := by
  apply (U_d.mul u_d).replace
  apply wave_ext
  intro t
  change atPhase vW t*atPhase u t+atPhase U t*(atPhase U t*atPhase vW t)=
    3*(atPhase u t*atPhase vW t)
  linear_combination atPhase vW t*U_sq t

def L (x y : ℝ) := x • vW+y • u
def W (x y : ℝ) := vW*L x y
def R (x y : ℝ) := u*L x y
def X₁ (x y : ℝ) := u-y • R x y+(x/2) • W x y
def X₂ (x y : ℝ) := -vW+x • R x y+(y/2) • W x y
def fast (x y : ℝ) := (1/2:ℝ) • (U*L x y)
def B₁ (x y : ℝ) := (x/2) • ((1:Wave)+u^2)-(y/2) • (u*vW)
def B₂ (x y : ℝ) := (-2:ℝ) • R x y

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Uu_d
#print axioms ClosedSimilarity.Limits.Selected.Diff.scale

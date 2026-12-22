import Migration.Carrier.Macro.AdjointContinuity

/-! # Local estimate for a system with possibly coupled first-order terms -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {a b M T L s t : ℝ} {c : ℝ → ℝ → ℝ}

variable {f h : Field a b} {i j : ℝ}

def LowerTerms (c : ℝ → ℝ → ℝ) (M i j : ℝ) (f h : Field a b) :=
  ∀ t ∈ Ioo a b, ∀ r, ‖f.err i c t r‖^2 + ‖h.err j c t r‖^2 ≤
    M*(‖f.u t r‖^2+‖f.x t r‖^2+‖h.u t r‖^2+‖h.x t r‖^2)

variable (g : Reciprocal a b M T L c)

def mass (g : Reciprocal a b M T L c) (f h : Field a b) (t r : ℝ) :=
  g.w t r * (‖f.u t r‖^2+‖h.u t r‖^2)

theorem mass_cont (f h : Field a b) : Continuous (Function.uncurry (mass g f h)) :=
  g.cw.mul ((f.cu.norm.pow 2).add (h.cu.norm.pow 2))

theorem mass_zero {r : ℝ} (ht : t ∈ Ioo a b) (p : mass g f h t r = 0) :
    f.u t r = 0 ∧ h.u t r = 0 := by
  have x := (mul_eq_zero.mp p).resolve_left (g.pos t ht r).ne'
  constructor <;> apply norm_eq_zero.mp <;> nlinarith only [x,sq_nonneg ‖f.u t r‖,
    sq_nonneg ‖h.u t r‖]

theorem paired_lower (u : i^2=1) (v : j^2=1) (l : LowerTerms c M i j f h)
    (ht : t ∈ Ioo a b) (r : ℝ) :
    mass g f h t r ≤
      (f.dt g i t r+h.dt g j t r) +
      2*rate a (growth M T L) t*(f.en g i t r+h.en g j t r) +
      (f.dx i L (growth M T L) t r+h.dx j L (growth M T L) t r) := by
  refine (defect_pair (g.pos t ht r).le (l t ht r)).trans ?_
  rw [mul_add]
  linarith only [f.local_estimate g i u ht r,h.local_estimate g j v ht r]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.paired_lower
#print axioms MigrationGeometry.Carrier.Macro.mass_zero

import SolitonClassification.Mirror.SignedAveraging

/-! # All noncircular axes are transverse regardless of the number of quadrants -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

variable {a : ℝ} (i : 0<a)
include i

theorem axis_x (n : ℕ) : abscissa a (elapsedAt n a)=0 :=
  congrArg (fun z : State => z.1.1) (at_axis i n)
theorem axis_y (n : ℕ) : ordinate a (elapsedAt n a)= -D*axisValue n a :=
  congrArg (fun z : State => z.1.2) (at_axis i n)
theorem axis_w (n : ℕ) : width a (elapsedAt n a)=axisMass n a :=
  congrArg (fun z : State => z.2.1.1) (at_axis i n)

theorem axis_factor (e : a≠1) (n : ℕ) :
    3*γ-(-D*axisValue n a)^2≠0 := by
  have w := (axis_pos i n).1
  rw [←D_sq,mul_pow,neg_sq]
  intro h
  have m : axisValue n a^2=1 :=
    mul_left_cancel₀ (sq_pos_of_pos D_pos).ne' (by rw [mul_one];exact (sub_eq_zero.mp h).symm)
  exact axis_ne_one i e n ((sq_eq_sq₀ w.le zero_le_one).mp (by rw [m,one_pow]))

theorem derivative_ne (e : a≠1) (n : ℕ) : deriv (abscissa a) (elapsedAt n a)≠0 := by
  rw [(abscissa_d i _).deriv,axis_x i,axis_y i]
  apply mul_ne_zero (one_div_ne_zero (width_pos i _).ne')
  intro b
  exact axis_factor i e n (by linarith only [b])

theorem shooting_ne {N : ℕ} {S : Flights} {σ : ℝ} (h : Sign σ) (e : a≠1) (n : ℕ)
    (v : ∀ᶠ u in 𝓝 (a,elapsedAt n a), Active σ N S u) :
    Shooting.slope (sectionX S) a (elapsedAt n a) ⊤≠0 := by
  refine Shooting.simple v.self_of_nhds.x_cd ?_ (abscissa_d i _).differentiableAt.hasDerivAt
    (derivative_ne i e n)
  have c : Continuous (fun H : ℝ => (a,H)) := continuous_const.prodMk continuous_id'
  exact ((c.tendsto _).eventually v).mono fun _ p => p.horizontal h

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.axis_factor
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.derivative_ne
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.shooting_ne

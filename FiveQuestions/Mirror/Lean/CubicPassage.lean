module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Algebra of the frozen transition and of transport between sections.
The Taylor coefficients are in ordinary monomials, without factorials. -/
public noncomputable section
namespace FiveQuestions.CubicPassage

/-- The coefficient left after subtracting the potential.
Here s = R', w = R''/2 and g = I_KK/2 along the diagonal. -/
def obstruction (x b g d s w u f v : ℝ) : ℝ :=
  (v-d*f)*x^3 - s*b*u*x^2 - (w*x-g*s)*b^3/3

/-- If the potential cancels the first two orders, the third-order
Taylor comparison is equivalent to a version without division by x. -/
theorem coefficient_test {x b g d s w u f v C : ℝ} (hx : x ≠ 0) :
    2*v = 2*d*f + 2*(s/x)*b*u + 2*(w*x-g*s)/x^3*b^3/3 + C*(2*b)^3 ↔
    obstruction x b g d s w u f v = 4*x^3*b^3*C := by
  unfold obstruction
  field_simp
  constructor <;> intro h <;> linarith only [h]

/-- A strict interval for the cleared obstruction excludes a
coboundary whenever the input coordinates are nonsingular. -/
theorem no_potential {x b g d s w u f v : ℝ} (hx : x ≠ 0)
    (hc : obstruction x b g d s w u f v < -206/1000) :
    2*v ≠ 2*d*f + 2*(s/x)*b*u + 2*(w*x-g*s)/x^3*b^3/3 := by
  intro h
  have hh : obstruction x b g d s w u f v = 4*x^3*b^3*0 :=
    (coefficient_test hx).mp (by simpa using h)
  linarith

/-- A triangle of transitions, in coordinates transported from zero.
Cubic terms on the two radial edges must both be subtracted. -/
theorem gauge_change {p C u v r : ℝ} (hp : p ≠ 0)
    (h : p*r + C*((v-u)/p)^3 = C*(v/p)^3 - C*(u/p)^3) :
    r = (3*C/p^4)*u*v*(v-u) := by
  field_simp at h ⊢
  linarith only [h]

/-- The three linear factors give the exact signed area test for
nonvanishing of the third-order term. -/
theorem triangle_nonzero {p C u v r : ℝ} (hp : p ≠ 0) (hc : C ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hne : v ≠ u)
    (h : p*r + C*((v-u)/p)^3 = C*(v/p)^3 - C*(u/p)^3) : r ≠ 0 := by
  rw [gauge_change hp h]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero (mul_ne_zero (by norm_num) hc) (pow_ne_zero _ hp)) hu) hv)
    (sub_ne_zero.mpr hne)

/-- Exact transport from the diagonal. No Taylor expansion is needed
to verify all three vanishing conditions. -/
theorem transport_axes (T : ℝ → ℝ → ℝ → ℝ)
    (rev : ∀ a b z, T b a (T a b z) = z) (base : ∀ z, T 0 0 z = z)
    (inc : ∀ a, StrictMono (T a a)) (u v z : ℝ) (h : u = 0 ∨ v = 0 ∨ u = v) :
    T v 0 (T u v (T 0 u z)) = z := by
  rcases h with h | h | h
  · subst u
    rw [base, rev]
  · subst v
    rw [base, rev]
  · subst u
    have hid : ∀ x, T v v x = x := by
      intro x
      rcases lt_trichotomy (T v v x) x with hlt | he | hgt
      · have hh := inc v hlt
        rw [rev] at hh
        exact False.elim (lt_asymm hlt hh)
      · exact he
      · have hh := inc v hgt
        rw [rev] at hh
        exact False.elim (lt_asymm hgt hh)
    rw [hid, rev]

/-- The common second-order freedom in the choice of coordinates
does not change whether the difference is zero. -/
theorem tail_coordinate_change {d h c A B : ℝ} (hd : d ≠ 0) (hh : h ≠ 0) :
    (d*A-c)/h^2 = (d*B-c)/h^2 ↔ A = B := by
  rw [div_left_inj' (pow_ne_zero 2 hh), sub_left_inj, mul_right_inj' hd]

/-- Differentiating one mixed step on the incoming axis and normalizing
by its unstable coordinate. -/
theorem conormal_step {a b e u B D : ℝ} (ha : a ≠ 0) (hu : u ≠ 0)
    (h : B = b*D + u*e) :
    B / (u*a) = (b/a)*(D/u)+e/a := by
  rw [h]
  field_simp

/-- The outgoing sign reverses under reflection. -/
theorem pair_transfer {h k t A B x y : ℝ}
    (hx : x = -(A*h)*(t*k)) (hy : y = (B*k)*(t*h)) :
    x + y = t*h*k*(B-A) := by
  rw [hx,hy]
  ring

#print axioms coefficient_test
#print axioms no_potential
#print axioms gauge_change
#print axioms triangle_nonzero
#print axioms transport_axes
#print axioms tail_coordinate_change
#print axioms conormal_step
#print axioms pair_transfer
end FiveQuestions.CubicPassage

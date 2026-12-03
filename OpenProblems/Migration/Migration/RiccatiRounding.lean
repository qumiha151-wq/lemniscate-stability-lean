import Migration.RiccatiMixedCertificate

namespace MigrationGeometry.NormalJacobi.Rounding

structure Bound where
  center : ℕ
  error : ℕ
  deriving Repr

/-- All nine field pairs have one shared positive denominator. The three
residual coefficient norms use the separate denominator 40*(2^42)^4. -/
structure Row where
  source : ℕ
  denominator : ℕ
  v : Bound
  w : Bound
  j : Bound
  c : Bound
  b : Bound
  a : Bound
  dc : Bound
  db : Bound
  da : Bound
  norm0 : ℕ
  norm1 : ℕ
  normX : ℕ
  charge : ℕ
  deriving Repr

def F : ℕ := 2^42

def mulError (x y : Bound) := x.center*y.error+y.center*x.error+x.error*y.error

def pow4Error (x : Bound) := x.error*(4*x.center^3+6*x.center^2*x.error+
  4*x.center*x.error^2+x.error^3)

/-- Numerators over 40*denominator^4. -/
def Row.error0 (r : Row) := 120*mulError r.w r.w*r.denominator^2+
  140*mulError r.v r.j*r.denominator^2+50*pow4Error r.v+
  40*r.dc.error*r.denominator^3+40*mulError r.b r.b*r.denominator^2

def Row.error1 (r : Row) := 100*mulError r.v r.v*r.denominator^2+
  40*r.da.error*r.denominator^3+80*r.b.error*r.denominator^3+
  40*mulError r.a r.a*r.denominator^2

def Row.errorX (r : Row) := 40*(r.db.error+r.c.error)*r.denominator^3+
  40*mulError r.b r.a*r.denominator^2

abbrev Row.covered (r : Row) (n e : ℕ) := ((n+r.normX)*r.denominator^4+
  (e+r.errorX)*F^4)*MixedCertificate.scale ≤ r.charge*40*F^4*r.denominator^4

def Row.passes (r : Row) := decide (0<r.denominator ∧
  r.covered r.norm0 r.error0 ∧ r.covered r.norm1 r.error1)

/-- Error in multiplying two rounded pointwise values. -/
theorem product_error {x y x₀ y₀ X Y e f : ℝ}
    (hx : |x₀|≤X) (hy : |y₀|≤Y) (he : |x-x₀|≤e) (hf : |y-y₀|≤f) :
    |x*y-x₀*y₀|≤X*f+Y*e+e*f := by
  calc |x*y-x₀*y₀| = |x₀*(y-y₀)+y₀*(x-x₀)+(x-x₀)*(y-y₀)| := by congr 1; ring
       _ ≤ |x₀*(y-y₀)+y₀*(x-x₀)|+|(x-x₀)*(y-y₀)| := abs_add_le .. 
       _ ≤ (|x₀*(y-y₀)|+|y₀*(x-x₀)|)+|(x-x₀)*(y-y₀)| :=
         add_le_add_left (abs_add_le ..) _
       _ ≤ _ := by
         simp only [abs_mul]
         exact add_le_add (add_le_add (mul_le_mul hx hf (abs_nonneg _) ((abs_nonneg _).trans hx))
           (mul_le_mul hy he (abs_nonneg _) ((abs_nonneg _).trans hy)))
           (mul_le_mul he hf (abs_nonneg _) ((abs_nonneg _).trans he))

end MigrationGeometry.NormalJacobi.Rounding
#print axioms MigrationGeometry.NormalJacobi.Rounding.product_error

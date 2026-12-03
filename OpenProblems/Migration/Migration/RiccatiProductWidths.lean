import Migration.RiccatiPackedProduct
import Migration.RiccatiRoundingCertificate

namespace MigrationGeometry.NormalJacobi.Rounding

/-- Bytes per coefficient in the archived cyclic replay. -/
def Row.packedBytes (r : Row) : ℕ :=
  if (54≤r.source ∧ r.source≤64) ∨ 170≤r.source then 23 else 24

/-- Triangle bounds on the three centered residual coefficient sums with
the denominator of the input-field norms cleared. -/
def Row.centerCap (r : Row) : ℕ :=
  let d:=r.denominator
  let v:=r.v.center
  let w:=r.w.center
  let j:=r.j.center
  let b:=r.b.center
  let a:=r.a.center
  let top:=39*d^4+(120*w^2+140*v*j+40*b^2)*d^2+50*v^4+40*r.dc.center*d^3
  let low:=d^4+(100*v^2+40*a^2)*d^2+(40*r.da.center+80*b)*d^3
  let cross:=40*(r.db.center+r.c.center)*d^3+40*b*a*d^2
  max top (max low cross)

def Row.hasDigitSpace (r : Row) : Bool :=
  decide (2*r.centerCap*F^4+2*r.denominator^4 ≤ (2^(8*r.packedBytes))*r.denominator^4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_source_widths : allRows.length=181 ∧ allRows.all Row.hasDigitSpace=true := by
  decide +kernel

/-- At the actual width for the row, any two coefficients subject to the
common triangle bound differ by at most B-2. -/
theorem coeff_difference_fits {r : Row} (row : r∈allRows) (den : 0<r.denominator)
    {p q : ℤ} (hp : p.natAbs*r.denominator^4≤r.centerCap*F^4)
    (hq : q.natAbs*r.denominator^4≤r.centerCap*F^4) :
    |p-q| ≤ (2:ℤ)^(8*r.packedBytes)-2 := by
  have ok:=List.all_eq_true.mp all_source_widths.2 r row
  have width := of_decide_eq_true (show decide _=true from ok)
  change 2*r.centerCap*F^4+2*r.denominator^4≤(2^(8*r.packedBytes))*r.denominator^4 at width
  have two : (p.natAbs+q.natAbs+2)*r.denominator^4≤(2^(8*r.packedBytes))*r.denominator^4 := by
    calc
      _ = p.natAbs*r.denominator^4+q.natAbs*r.denominator^4+2*r.denominator^4 := by ring
      _ ≤ r.centerCap*F^4+r.centerCap*F^4+2*r.denominator^4 :=
        Nat.add_le_add_right (Nat.add_le_add hp hq) _
      _ ≤ _ := by convert width using 1; ring
  have pos : 0<r.denominator^4 := Nat.pow_pos den
  have n : p.natAbs+q.natAbs+2≤2^(8*r.packedBytes) := Nat.le_of_mul_le_mul_right two pos
  have iz : |p|+|q|+2≤(2:ℤ)^(8*r.packedBytes) := by
    rw [←Int.natCast_natAbs,←Int.natCast_natAbs]
    exact_mod_cast n
  have bound : |p-q|≤|p|+|q| := abs_sub p q
  omega

end MigrationGeometry.NormalJacobi.Rounding
#print axioms MigrationGeometry.NormalJacobi.Rounding.coeff_difference_fits

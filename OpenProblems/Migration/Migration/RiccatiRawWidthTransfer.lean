import Migration.FourierSource226Weights
import Migration.FourierCertifiedSource
import Migration.RiccatiProductWidths

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input
open FourierWitness

def CertifiedSource.poly (s : CertifiedSource) (k : FieldIndex) : Poly :=
  centerPoly (s.arrays.spec k) (s.arrays.raw k)

theorem CertifiedSource.mass (s : CertifiedSource) (k : FieldIndex) :
    weight (s.poly k)≤((k.bound s.row).center:ℝ)*F/s.row.denominator := by
  have q:=s.valid k
  have ⟨_,_,hL,hc,_⟩:=of_decide_eq_true (show decide _=true from q)
  have hl : 0<(s.row.denominator:ℝ) := by exact_mod_cast hL
  apply (le_div_iff₀ hl).2
  have h:=weight_centerPoly_signed (s.arrays.spec k) (s.arrays.raw k)
  rw [signedSize_sum] at h
  apply (mul_le_mul_of_nonneg_right h hl.le).trans_eq
  have he : (counts (s.arrays.spec k) (s.arrays.raw k)).1*s.row.denominator=(k.bound s.row).center*F := hc
  exact_mod_cast he

def topCap (r : Row) : ℕ :=
  let d:=r.denominator
  39*d^4+(120*r.w.center^2+140*r.v.center*r.j.center+40*r.b.center^2)*d^2+
    50*r.v.center^4+40*r.dc.center*d^3

def lowCap (r : Row) : ℕ :=
  let d:=r.denominator
  d^4+(100*r.v.center^2+40*r.a.center^2)*d^2+(40*r.da.center+80*r.b.center)*d^3

def crossCap (r : Row) : ℕ :=
  let d:=r.denominator
  40*(r.db.center+r.c.center)*d^3+40*r.b.center*r.a.center*d^2

theorem row_caps (r : Row) : r.centerCap=max (topCap r) (max (lowCap r) (crossCap r)) := by rfl

private theorem positiveDen (s : CertifiedSource) : 0<(s.row.denominator:ℝ) := by
  have ⟨_,_,hL,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid .v)
  exact_mod_cast hL

theorem CertifiedSource.cross_mass (s : CertifiedSource) :
    weight (Source226.crossPolynomial F (s.poly .db) (s.poly .c) (s.poly .b) (s.poly .a))*
      (40*(F:ℝ)^2)*s.row.denominator^4 ≤ (crossCap s.row:ℝ)*F^4 := by
  have h:=weight_sub_le (weight_realScale_le (F:ℝ) (weight_add_le (s.mass .db) (s.mass .c)))
    (weight_mul_le (s.mass .b) (s.mass .a))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity : 0≤40*(F:ℝ)^2))
    (by positivity : 0≤(s.row.denominator:ℝ)^4)).trans_eq
  simp only [FieldIndex.bound,crossCap,abs_of_nonneg (by positivity : 0≤(F:ℝ))]
  push_cast
  field_simp [(positiveDen s).ne']

theorem CertifiedSource.low_mass (s : CertifiedSource) :
    weight (Source226.lowPolynomial F (s.poly .v) (s.poly .da) (s.poly .b) (s.poly .a))*
      (F:ℝ)^2*s.row.denominator^4 ≤ (lowCap s.row:ℝ)*F^4 := by
  have h:=weight_sub_le (weight_add_le (weight_add_le (weight_sub_le
    (weight_real_C (-(F:ℝ)^2)).le (weight_realScale_le 100 (weight_mul_le (s.mass .v) (s.mass .v))))
    (weight_realScale_le (40*(F:ℝ)) (s.mass .da))) (weight_realScale_le (80*(F:ℝ)) (s.mass .b)))
    (weight_realScale_le 40 (weight_mul_le (s.mass .a) (s.mass .a)))
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity : 0≤(F:ℝ)^2))
    (by positivity : 0≤(s.row.denominator:ℝ)^4)).trans_eq
  simp only [FieldIndex.bound,lowCap,abs_neg]
  push_cast
  rw [abs_of_nonneg (by positivity : 0≤(F:ℝ)^2),
    abs_of_nonneg (by positivity : 0≤(100:ℝ)),abs_of_nonneg (by positivity : 0≤40*(F:ℝ)),
    abs_of_nonneg (by positivity : 0≤80*(F:ℝ)),abs_of_nonneg (by positivity : 0≤(40:ℝ))]
  field_simp [(positiveDen s).ne']
  ring

theorem CertifiedSource.top_mass (s : CertifiedSource) :
    weight (Source226.topPolynomial F (s.poly .v) (s.poly .w) (s.poly .j) (s.poly .dc) (s.poly .b))*
      s.row.denominator^4 ≤ (topCap s.row:ℝ)*F^4 := by
  have hv:=weight_mul_le (s.mass .v) (s.mass .v)
  have h:=weight_sub_le (weight_add_le (weight_add_le (weight_add_le (weight_add_le
    (weight_real_C (39*(F:ℝ)^4)).le (weight_realScale_le (120*(F:ℝ)^2) (weight_mul_le (s.mass .w) (s.mass .w))))
    (weight_realScale_le (140*(F:ℝ)^2) (weight_mul_le (s.mass .v) (s.mass .j))))
    (weight_realScale_le 50 (weight_mul_le hv hv))) (weight_realScale_le (40*(F:ℝ)^3) (s.mass .dc)))
    (weight_realScale_le (40*(F:ℝ)^2) (weight_mul_le (s.mass .b) (s.mass .b)))
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0≤(s.row.denominator:ℝ)^4)).trans_eq
  simp only [FieldIndex.bound,topCap]
  push_cast
  rw [abs_of_nonneg (by positivity : 0≤39*(F:ℝ)^4),abs_of_nonneg (by positivity : 0≤120*(F:ℝ)^2),
    abs_of_nonneg (by positivity : 0≤140*(F:ℝ)^2),abs_of_nonneg (by positivity : 0≤(50:ℝ)),
    abs_of_nonneg (by positivity : 0≤40*(F:ℝ)^3),abs_of_nonneg (by positivity : 0≤40*(F:ℝ)^2)]
  field_simp [(positiveDen s).ne']
  ring

/-- Coefficient weights of residuals expressed in the common integer
units 40 F⁴ fit strictly inside the signed digit interval of this row. -/
theorem CertifiedSource.weight_half_base (s : CertifiedSource) (hr : s.row∈allRows) (p : Poly)
    (hp : weight p*s.row.denominator^4 ≤ (s.row.centerCap:ℝ)*F^4) :
    weight p<(2:ℝ)^(8*s.row.packedBytes)/2 := by
  have ok:=List.all_eq_true.mp all_source_widths.2 s.row hr
  have q:=of_decide_eq_true (show decide _=true from ok)
  change 2*s.row.centerCap*F^4+2*s.row.denominator^4≤2^(8*s.row.packedBytes)*s.row.denominator^4 at q
  have hq : 2*(s.row.centerCap:ℝ)*F^4+2*(s.row.denominator:ℝ)^4≤
      (2:ℝ)^(8*s.row.packedBytes)*(s.row.denominator:ℝ)^4 := by exact_mod_cast q
  have hd:=pow_pos (positiveDen s) 4
  apply (lt_div_iff₀ (by norm_num)).2
  apply (mul_lt_mul_iff_left₀ hd).1
  linarith only [hq,hd,hp]

theorem CertifiedSource.cleared_weights (s : CertifiedSource) (hr : s.row∈allRows) :
    let x:=Source226.crossPolynomial F (s.poly .db) (s.poly .c) (s.poly .b) (s.poly .a)
    let y:=Source226.lowPolynomial F (s.poly .v) (s.poly .da) (s.poly .b) (s.poly .a)
    let z:=Source226.topPolynomial F (s.poly .v) (s.poly .w) (s.poly .j) (s.poly .dc) (s.poly .b)
    let H:=(2:ℝ)^(8*s.row.packedBytes)/2
    weight (realScale (40*(F:ℝ)^2) x)<H ∧ weight (realScale ((F:ℝ)^2) y)<H ∧ weight z<H := by
  dsimp only
  have hx : (crossCap s.row:ℝ)≤s.row.centerCap := by
    exact_mod_cast (show crossCap s.row≤s.row.centerCap from (le_max_right _ _).trans (le_max_right _ _))
  have hy : (lowCap s.row:ℝ)≤s.row.centerCap := by
    exact_mod_cast (show lowCap s.row≤s.row.centerCap from (le_max_left _ _).trans (le_max_right _ _))
  have hz : (topCap s.row:ℝ)≤s.row.centerCap := by
    exact_mod_cast (show topCap s.row≤s.row.centerCap from le_max_left _ _)
  have hp : 0≤(F:ℝ)^4 := by positivity
  have hd : 0≤(s.row.denominator:ℝ)^4 := by positivity
  refine ⟨s.weight_half_base hr _ ?_,s.weight_half_base hr _ ?_,s.weight_half_base hr _ ?_⟩
  · apply (mul_le_mul_of_nonneg_right (weight_realScale_le _ le_rfl) hd).trans
    rw [abs_of_nonneg (by positivity : 0≤40*(F:ℝ)^2),mul_comm (40*(F:ℝ)^2)]
    exact s.cross_mass.trans (mul_le_mul_of_nonneg_right hx hp)
  · apply (mul_le_mul_of_nonneg_right (weight_realScale_le _ le_rfl) hd).trans
    rw [abs_of_nonneg (by positivity : 0≤(F:ℝ)^2),mul_comm ((F:ℝ)^2)]
    exact s.low_mass.trans (mul_le_mul_of_nonneg_right hy hp)
  · exact s.top_mass.trans (mul_le_mul_of_nonneg_right hz hp)

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.cleared_weights

import Migration.FourierCross225
import Migration.FourierZero224to226

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input
open FourierWitness SourceBatch200to226

theorem CertifiedSource.cross_actual_bound (s : CertifiedSource) (hz : s.arrays.realZero=true)
    (weight_eq : (40*(F:ℝ)^2)*weight s.crossPoly=(s.row.normX:ℝ)) (t x : ℝ) :
    let g := fun k=>(s.arrays.value k t x).actual
    |riccati01 (g .db) (g .c) (g .b) (g .a)| ≤
      (s.row.normX:ℝ)/(40*(F:ℝ)^4)+(s.row.errorX:ℝ)/(40*(s.row.denominator:ℝ)^4) := by
  let v:=fun k=>s.arrays.value k t x
  let q:=riccati01 (v .db).center (v .c).center (v .b).center (v .a).center
  let p:=riccati01 (v .db).actual (v .c).actual (v .b).actual (v .a).actual
  have hf : 0<(F:ℝ) := by norm_num [F]
  have eq : eval t x s.crossPoly=(((F:ℝ)^2*q:ℝ):ℂ) := by
    simp only [CertifiedSource.crossPoly,Source226.crossPolynomial,realScale,map_sub,map_mul,map_add,eval_C,
      s.field_character hz,q,v,riccati01]
    push_cast
    ring
  have raw:=eval_bound s.crossPoly t x
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (F:ℝ))] at raw
  have center : |q|≤(s.row.normX:ℝ)/(40*(F:ℝ)^4) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [←weight_eq]
    linarith only [mul_le_mul_of_nonneg_left raw (show 0≤40*(F:ℝ)^2 by positivity)]
  have ⟨_,_,hd,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid .v)
  have err := cross_error s.row hd _ _ _ _ (s.field_agrees .db t x) (s.field_agrees .c t x)
    (s.field_agrees .b t x) (s.field_agrees .a t x)
  change |p-q|≤_ at err
  change |p|≤_
  calc
    |p| = |(p-q)+q| := by rw [sub_add_cancel]
    _ ≤ |p-q|+|q| := abs_add_le .. 
    _ ≤ _ := by linarith only [err,center]

theorem Source225.raw_cross_bound (t x : ℝ) :
    let v := fun k=>(source225.arrays.value k t x).actual
    |riccati01 (v .db) (v .c) (v .b) (v .a)| ≤
      (source225.row.normX:ℝ)/(40*(F:ℝ)^4)+(source225.row.errorX:ℝ)/(40*(source225.row.denominator:ℝ)^4) :=
  source225.cross_actual_bound VerifiedZero.source225 Source225.cross_weight_exact t x

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source225.raw_cross_bound

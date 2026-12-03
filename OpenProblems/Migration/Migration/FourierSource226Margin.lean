import Migration.FourierSource226Boxes

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source226
open FourierWitness

private theorem norm_bound {p : Poly} {t x r : ℝ} (h : eval t x p=(r:ℂ)) :
    |r|≤weight p := by
  have m:=eval_bound p t x
  rwa [h,Complex.norm_real,Real.norm_eq_abs] at m

theorem top_center_bound (t x : ℝ) :
    (40*(F:ℝ)^4)*|riccati00 (vField t x).center (wField t x).center (jField t x).center
      (dcField t x).center (bField t x).center-1/40|≤weight (topPolynomial F vPoly wPoly jPoly dcPoly bPoly) := by
  have hv : eval t x vPoly=(((F:ℝ)*(vField t x).center:ℝ):ℂ) := v_centerPoly_eval t x
  have hw : eval t x wPoly=(((F:ℝ)*(wField t x).center:ℝ):ℂ) := w_centerPoly_eval t x
  have hj : eval t x jPoly=(((F:ℝ)*(jField t x).center:ℝ):ℂ) := j_centerPoly_eval t x
  have hd : eval t x dcPoly=(((F:ℝ)*(dcField t x).center:ℝ):ℂ) := dc_centerPoly_eval t x
  have hb : eval t x bPoly=(((F:ℝ)*(bField t x).center:ℝ):ℂ) := b_centerPoly_eval t x
  rw [←abs_of_nonneg (show 0≤40*(F:ℝ)^4 by positivity),←abs_mul]
  apply norm_bound (t:=t) (x:=x)
  simp only [topPolynomial,realScale,map_add,map_sub,map_mul,eval_C,hv,hw,hj,hd,hb,riccati00]
  push_cast
  ring

theorem low_center_bound (t x : ℝ) :
    (40*(F:ℝ)^2)*|riccati11 (vField t x).center (daField t x).center (bField t x).center
      (aField t x).center-1/40|≤weight (lowPolynomial F vPoly daPoly bPoly aPoly) := by
  have hv : eval t x vPoly=(((F:ℝ)*(vField t x).center:ℝ):ℂ) := v_centerPoly_eval t x
  have hd : eval t x daPoly=(((F:ℝ)*(daField t x).center:ℝ):ℂ) := da_centerPoly_eval t x
  have hb : eval t x bPoly=(((F:ℝ)*(bField t x).center:ℝ):ℂ) := b_centerPoly_eval t x
  have ha : eval t x aPoly=(((F:ℝ)*(aField t x).center:ℝ):ℂ) := a_centerPoly_eval t x
  rw [←abs_of_nonneg (show 0≤40*(F:ℝ)^2 by positivity),←abs_mul]
  apply norm_bound (t:=t) (x:=x)
  simp only [lowPolynomial,realScale,map_add,map_sub,map_mul,eval_C,hv,hd,hb,ha,riccati11]
  push_cast
  ring

theorem cross_center_bound (t x : ℝ) :
    (F:ℝ)^2*|riccati01 (dbField t x).center (cField t x).center (bField t x).center
      (aField t x).center|≤weight (crossPolynomial F dbPoly cPoly bPoly aPoly) := by
  have hd : eval t x dbPoly=(((F:ℝ)*(dbField t x).center:ℝ):ℂ) := db_centerPoly_eval t x
  have hc : eval t x cPoly=(((F:ℝ)*(cField t x).center:ℝ):ℂ) := c_centerPoly_eval t x
  have hb : eval t x bPoly=(((F:ℝ)*(bField t x).center:ℝ):ℂ) := b_centerPoly_eval t x
  have ha : eval t x aPoly=(((F:ℝ)*(aField t x).center:ℝ):ℂ) := a_centerPoly_eval t x
  rw [←abs_of_nonneg (sq_nonneg (F:ℝ)),←abs_mul]
  apply norm_bound (t:=t) (x:=x)
  simp only [crossPolynomial,realScale,map_add,map_sub,map_mul,eval_C,hd,hc,hb,ha,riccati01]
  push_cast
  ring

/-- Three finite coefficient-weight identities supply all phase-dependent premises in
the row-226 matrix estimate, uniformly for real time and space phases. -/
theorem raw_matrix_margin_of_weights
    (top : weight (topPolynomial F vPoly wPoly jPoly dcPoly bPoly)=(certifiedRow.norm0:ℝ))
    (low : (F:ℝ)^2*weight (lowPolynomial F vPoly daPoly bPoly aPoly)=(certifiedRow.norm1:ℝ))
    (cross : (40*(F:ℝ)^2)*weight (crossPolynomial F dbPoly cPoly bPoly aPoly)=(certifiedRow.normX:ℝ))
    (t x : ℝ) :
    1/40-(certifiedRow.charge:ℝ)/MixedCertificate.scale+
      |riccati01 (dbField t x).actual (cField t x).actual (bField t x).actual (aField t x).actual| ≤
      riccati00 (vField t x).actual (wField t x).actual (jField t x).actual (dcField t x).actual (bField t x).actual ∧
    1/40-(certifiedRow.charge:ℝ)/MixedCertificate.scale+
      |riccati01 (dbField t x).actual (cField t x).actual (bField t x).actual (aField t x).actual| ≤
      riccati11 (vField t x).actual (daField t x).actual (bField t x).actual (aField t x).actual := by
  have hF : 0<(F:ℝ) := by norm_num [F]
  apply raw_matrix_margin t x <;> apply (le_div_iff₀ (by positivity)).2
  · rw [←top,mul_comm];exact top_center_bound t x
  · rw [←low]
    linarith only [mul_le_mul_of_nonneg_left (low_center_bound t x) (sq_nonneg (F:ℝ))]
  · rw [←cross]
    linarith only [mul_le_mul_of_nonneg_left (cross_center_bound t x)
      (show 0≤40*(F:ℝ)^2 by positivity)]

end MigrationGeometry.NormalJacobi.Rounding.Input.Source226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source226.raw_matrix_margin_of_weights

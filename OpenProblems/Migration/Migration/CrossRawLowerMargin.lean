import Migration.CrossRawDiagonalEval

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding

/-- For the lower diagonal, only its own center enclosure and the
off-diagonal center enclosure enter the transfer to the actual fields. -/
theorem lower_matrix_margin (r : Row) (hr : r.passes=true) (v da b a db c : Value)
    (hv : agrees r.denominator r.v v) (hd : agrees r.denominator r.da da)
    (hb : agrees r.denominator r.b b) (ha : agrees r.denominator r.a a)
    (he : agrees r.denominator r.db db) (hc : agrees r.denominator r.c c)
    (center1 : |riccati11 v.center da.center b.center a.center-1/40|≤(r.norm1:ℝ)/(40*(F:ℝ)^4))
    (centerX : |riccati01 db.center c.center b.center a.center|≤(r.normX:ℝ)/(40*(F:ℝ)^4)) :
    1/40-(r.charge:ℝ)/MixedCertificate.scale+|riccati01 db.actual c.actual b.actual a.actual|≤
      riccati11 v.actual da.actual b.actual a.actual := by
  obtain ⟨hp,_,h₁⟩ : 0<r.denominator ∧ r.covered r.norm0 r.error0 ∧ r.covered r.norm1 r.error1 :=
    of_decide_eq_true (show decide _ = true from hr)
  have d₁ := diagonal1_error r hp v da b a hv hd hb ha
  have dX := cross_error r hp db c b a he hc hb ha
  have x := abs_sub_le (riccati01 db.actual c.actual b.actual a.actual)
    (riccati01 db.center c.center b.center a.center) 0
  simp only [sub_zero] at x
  linarith only [covered_real r hp h₁,(abs_le.mp center1).1,(abs_le.mp d₁).1,x,dX,centerX]

end MigrationGeometry.NormalJacobi.Rounding

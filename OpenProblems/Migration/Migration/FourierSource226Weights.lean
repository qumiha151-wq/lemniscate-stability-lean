import Migration.FourierCoefficientWeight
import Migration.FourierSource226Characters

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source226
open FourierWitness

abbrev vPoly := centerPoly vSpec angle
theorem v_weight : weight vPoly≤16*(F:ℝ) :=
  centerPoly_weight_of_fits vSpec angle certifiedRow.denominator 16 certifiedRow.v v_fits (by decide)

abbrev wPoly := centerPoly wSpec angle
theorem w_weight : weight wPoly≤16*(F:ℝ) :=
  centerPoly_weight_of_fits wSpec angle certifiedRow.denominator 16 certifiedRow.w w_fits (by decide)

abbrev jPoly := centerPoly jSpec angle
theorem j_weight : weight jPoly≤16*(F:ℝ) :=
  centerPoly_weight_of_fits jSpec angle certifiedRow.denominator 16 certifiedRow.j j_fits (by decide)

abbrev cPoly := centerPoly cSpec witnessC
theorem c_weight : weight cPoly≤16*(F:ℝ) :=
  centerPoly_weight_of_fits cSpec witnessC certifiedRow.denominator 16 certifiedRow.c c_fits (by decide)

abbrev bPoly := centerPoly bSpec witnessB
theorem b_weight : weight bPoly≤16*(F:ℝ) :=
  centerPoly_weight_of_fits bSpec witnessB certifiedRow.denominator 16 certifiedRow.b b_fits (by decide)

abbrev aPoly := centerPoly aSpec witnessA
theorem a_weight : weight aPoly≤16*(F:ℝ) :=
  centerPoly_weight_of_fits aSpec witnessA certifiedRow.denominator 16 certifiedRow.a a_fits (by decide)

abbrev dcPoly := centerPoly dcSpec witnessC
theorem dc_weight : weight dcPoly≤16*(F:ℝ) :=
  centerPoly_weight_of_fits dcSpec witnessC certifiedRow.denominator 16 certifiedRow.dc dc_fits (by decide)

abbrev dbPoly := centerPoly dbSpec witnessB
theorem db_weight : weight dbPoly≤16*(F:ℝ) :=
  centerPoly_weight_of_fits dbSpec witnessB certifiedRow.denominator 16 certifiedRow.db db_fits (by decide)

abbrev daPoly := centerPoly daSpec witnessA
theorem da_weight : weight daPoly≤16*(F:ℝ) :=
  centerPoly_weight_of_fits daSpec witnessA certifiedRow.denominator 16 certifiedRow.da da_fits (by decide)

def crossPolynomial (f : ℝ) (db c b a : Poly) : Poly :=
  realScale f (db+c)-b*a

def lowPolynomial (f : ℝ) (v da b a : Poly) : Poly :=
  C ((-f^2:ℝ):ℂ)-realScale 100 (v*v)+realScale (40*f) da+realScale (80*f) b-realScale 40 (a*a)

def topPolynomial (f : ℝ) (v w j dc b : Poly) : Poly :=
  C ((39*f^4:ℝ):ℂ)+realScale (120*f^2) (w*w)+realScale (140*f^2) (v*j)+
    realScale 50 ((v*v)*(v*v))+realScale (40*f^3) dc-realScale (40*f^2) (b*b)

theorem cross_weight : weight (crossPolynomial F dbPoly cPoly bPoly aPoly)<(2:ℝ)^127 := by
  apply lt_of_le_of_lt (weight_sub_le (weight_realScale_le _ (weight_add_le db_weight c_weight))
    (weight_mul_le b_weight a_weight))
  norm_num [F]

theorem low_weight : weight (lowPolynomial F vPoly daPoly bPoly aPoly)<(2:ℝ)^127 := by
  apply lt_of_le_of_lt (weight_sub_le (weight_add_le (weight_add_le (weight_sub_le
    (weight_real_C _).le (weight_realScale_le _ (weight_mul_le v_weight v_weight)))
    (weight_realScale_le _ da_weight)) (weight_realScale_le _ b_weight))
    (weight_realScale_le _ (weight_mul_le a_weight a_weight)))
  norm_num [F]

theorem top_weight : weight (topPolynomial F vPoly wPoly jPoly dcPoly bPoly)<(2:ℝ)^191 := by
  have hv:=weight_mul_le v_weight v_weight
  apply lt_of_le_of_lt (weight_sub_le (weight_add_le (weight_add_le (weight_add_le (weight_add_le
    (weight_real_C _).le (weight_realScale_le _ (weight_mul_le w_weight w_weight)))
    (weight_realScale_le _ (weight_mul_le v_weight j_weight)))
    (weight_realScale_le _ (weight_mul_le hv hv))) (weight_realScale_le _ dc_weight))
    (weight_realScale_le _ (weight_mul_le b_weight b_weight)))
  norm_num [F]

end MigrationGeometry.NormalJacobi.Rounding.Input.Source226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source226.top_weight

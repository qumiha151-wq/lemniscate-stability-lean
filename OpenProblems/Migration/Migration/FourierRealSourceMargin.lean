import Migration.FourierCertifiedCharacters
import Migration.CrossRawGeneralMargin

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input
open FourierWitness Source226

structure ResidualWeights (s : CertifiedSource) : Prop where
  top : weight (topPolynomial F (s.poly .v) (s.poly .w) (s.poly .j) (s.poly .dc) (s.poly .b)) =
    (s.row.norm0:ℝ)
  low : (F:ℝ)^2 * weight (lowPolynomial F (s.poly .v) (s.poly .da) (s.poly .b) (s.poly .a)) =
    (s.row.norm1:ℝ)
  cross : (40*(F:ℝ)^2) * weight (crossPolynomial F (s.poly .db) (s.poly .c) (s.poly .b) (s.poly .a)) =
    (s.row.normX:ℝ)

theorem CertifiedSource.real_matrix (s : CertifiedSource) (h : s.arrays.realZero=true)
    (weights : ResidualWeights s) (t x : ℝ) :
    let g := fun k=>(s.arrays.value k t x).actual
    let lhs := 1/40-(s.row.charge:ℝ)/MixedCertificate.scale+|riccati01 (g .db) (g .c) (g .b) (g .a)|
    lhs≤riccati00 (g .v) (g .w) (g .j) (g .dc) (g .b) ∧ lhs≤riccati11 (g .v) (g .da) (g .b) (g .a) :=
  s.matrix_of_three_weights (s.zero_modes h) weights.top weights.low weights.cross t x

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.real_matrix

import Migration.FourierRealSourceMargin
import Migration.FourierZero176to181
import Migration.FourierZero182to187
import Migration.FourierZero188to193
import Migration.FourierZero194to199
import Migration.FourierZero200to205
import Migration.FourierZero206to211
import Migration.FourierZero212to217
import Migration.FourierZero218to223
import Migration.FourierZero224to226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch176to226

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem all_zero : sources.all (fun s=>s.arrays.realZero)=true := by
  change (SourceBatch176to226.source176.arrays.realZero && (SourceBatch176to226.source177.arrays.realZero && (SourceBatch176to226.source178.arrays.realZero && (SourceBatch176to226.source179.arrays.realZero && (SourceBatch176to226.source180.arrays.realZero && (SourceBatch176to226.source181.arrays.realZero && (SourceBatch176to226.source182.arrays.realZero && (SourceBatch176to226.source183.arrays.realZero && (SourceBatch176to226.source184.arrays.realZero && (SourceBatch176to226.source185.arrays.realZero && (SourceBatch176to226.source186.arrays.realZero && (SourceBatch176to226.source187.arrays.realZero && (SourceBatch176to226.source188.arrays.realZero && (SourceBatch176to226.source189.arrays.realZero && (SourceBatch176to226.source190.arrays.realZero && (SourceBatch176to226.source191.arrays.realZero && (SourceBatch176to226.source192.arrays.realZero && (SourceBatch176to226.source193.arrays.realZero && (SourceBatch176to226.source194.arrays.realZero && (SourceBatch176to226.source195.arrays.realZero && (SourceBatch176to226.source196.arrays.realZero && (SourceBatch176to226.source197.arrays.realZero && (SourceBatch176to226.source198.arrays.realZero && (SourceBatch176to226.source199.arrays.realZero && (SourceBatch200to226.source200.arrays.realZero && (SourceBatch200to226.source201.arrays.realZero && (SourceBatch200to226.source202.arrays.realZero && (SourceBatch200to226.source203.arrays.realZero && (SourceBatch200to226.source204.arrays.realZero && (SourceBatch200to226.source205.arrays.realZero && (SourceBatch200to226.source206.arrays.realZero && (SourceBatch200to226.source207.arrays.realZero && (SourceBatch200to226.source208.arrays.realZero && (SourceBatch200to226.source209.arrays.realZero && (SourceBatch200to226.source210.arrays.realZero && (SourceBatch200to226.source211.arrays.realZero && (SourceBatch200to226.source212.arrays.realZero && (SourceBatch200to226.source213.arrays.realZero && (SourceBatch200to226.source214.arrays.realZero && (SourceBatch200to226.source215.arrays.realZero && (SourceBatch200to226.source216.arrays.realZero && (SourceBatch200to226.source217.arrays.realZero && (SourceBatch200to226.source218.arrays.realZero && (SourceBatch200to226.source219.arrays.realZero && (SourceBatch200to226.source220.arrays.realZero && (SourceBatch200to226.source221.arrays.realZero && (SourceBatch200to226.source222.arrays.realZero && (SourceBatch200to226.source223.arrays.realZero && (SourceBatch200to226.source224.arrays.realZero && (SourceBatch200to226.source225.arrays.realZero && (SourceBatch200to226.source226.arrays.realZero && true)))))))))))))))))))))))))))))))))))))))))))))))))))=true
  simp only [VerifiedZero.source176,VerifiedZero.source177,VerifiedZero.source178,VerifiedZero.source179,VerifiedZero.source180,VerifiedZero.source181,VerifiedZero.source182,VerifiedZero.source183,VerifiedZero.source184,VerifiedZero.source185,VerifiedZero.source186,VerifiedZero.source187,VerifiedZero.source188,VerifiedZero.source189,VerifiedZero.source190,VerifiedZero.source191,VerifiedZero.source192,VerifiedZero.source193,VerifiedZero.source194,VerifiedZero.source195,VerifiedZero.source196,VerifiedZero.source197,VerifiedZero.source198,VerifiedZero.source199,VerifiedZero.source200,VerifiedZero.source201,VerifiedZero.source202,VerifiedZero.source203,VerifiedZero.source204,VerifiedZero.source205,VerifiedZero.source206,VerifiedZero.source207,VerifiedZero.source208,VerifiedZero.source209,VerifiedZero.source210,VerifiedZero.source211,VerifiedZero.source212,VerifiedZero.source213,VerifiedZero.source214,VerifiedZero.source215,VerifiedZero.source216,VerifiedZero.source217,VerifiedZero.source218,VerifiedZero.source219,VerifiedZero.source220,VerifiedZero.source221,VerifiedZero.source222,VerifiedZero.source223,VerifiedZero.source224,VerifiedZero.source225,VerifiedZero.source226,Bool.true_and]

theorem full_matrix (s : CertifiedSource) (hs : s∈sources) (hw : ResidualWeights s) (t x : ℝ) :
    let g:=fun k=>(s.arrays.value k t x).actual
    let lhs:=1/40-(s.row.charge:ℝ)/MixedCertificate.scale+|riccati01 (g .db) (g .c) (g .b) (g .a)|
    lhs≤riccati00 (g .v) (g .w) (g .j) (g .dc) (g .b) ∧ lhs≤riccati11 (g .v) (g .da) (g .b) (g .a) :=
  s.real_matrix (List.all_eq_true.mp all_zero s hs) hw t x

end MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch176to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch176to226.full_matrix

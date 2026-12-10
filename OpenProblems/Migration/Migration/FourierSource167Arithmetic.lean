import Migration.FourierPackedCounts
import Migration.FourierSource167Angle
import Migration.FourierSource167WitnessC
import Migration.FourierSource167WitnessB
import Migration.FourierSource167WitnessA

import Migration.FourierSource167Specs
import Migration.FourierSource167ArithmeticPart000
import Migration.FourierSource167ArithmeticPart001
import Migration.FourierSource167ArithmeticPart002
import Migration.FourierSource167ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source167






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 708858205974250614050258944 2826939273113970338411452682 469471006125077842=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17539488578162 45689403583686596758601728
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 708858205974250614050258944 2309932639449097681442244782 569361369343264014=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14331767764262 3015513159480029145583212036096
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 708858205974250614050258944 2718566443802323361419178568 643772485316271912=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16867099178088 185554785598831378600544915347734528
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 708858205974250614050258944 6591702488256470983878543126 459350732632313850=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 40897620830766 25068865113292800
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 708858205974250614050258944 3161186817567551408515463173 435496729674565622=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19613297182393 23767043346006016
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 708858205974250614050258944 3308029469788073844219776511 433079094239658707=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20524369113051 23635101950672896
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 708858205974250614050258944 11009741305242304106316541584 486717702939255192=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 68308942363344 1445552671650685648896
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 708858205974250614050258944 3961201986796325617496525266 488592750157784702=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24576918812506 1451121566103975755776
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 708858205974250614050258944 4521530360295211489581084652 492162202005014168=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 28053425435932 1461722846112759414784
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source167

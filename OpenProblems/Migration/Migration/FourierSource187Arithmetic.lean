import Migration.FourierPackedCounts
import Migration.FourierSource187Angle
import Migration.FourierSource187WitnessC
import Migration.FourierSource187WitnessB
import Migration.FourierSource187WitnessA

import Migration.FourierSource187Specs
import Migration.FourierSource187ArithmeticPart000
import Migration.FourierSource187ArithmeticPart001
import Migration.FourierSource187ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source187





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 105502305224485622513664000 379286905178584078520454000 51870442799846475=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15811232242544 25923802336667776957022208
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 105502305224485622513664000 298773331124003347981585500 61173231311277300=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12454884315228 1271690116932212537152115834880
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 105502305224485622513664000 327254957120624396659042500 69389699178146212=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13642190275780 60000657285513617837062921528541184
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 105502305224485622513664000 843071802689569995946189125 42795389281419000=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 35144909796421 15692229951619072
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 105502305224485622513664000 380900741323207814839788750 44234696095816500=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15878507800270 16219995532951552
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 105502305224485622513664000 436888095512789452905913500 45697991357120625=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18212437729436 16756557207306240
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 105502305224485622513664000 1349192575388571900453794250 48631807537891950=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 56243431708618 741735768976944791552
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 105502305224485622513664000 398573269317993068982942750 48091405125688650=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16615217770014 733493513155787096064
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 105502305224485622513664000 605623838182018040127305250 47749999265523450=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 25246479713314 728286366824128315392
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source187

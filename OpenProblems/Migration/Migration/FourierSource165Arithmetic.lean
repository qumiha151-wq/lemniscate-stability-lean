import Migration.FourierPackedCounts
import Migration.FourierSource165Angle
import Migration.FourierSource165WitnessC
import Migration.FourierSource165WitnessB
import Migration.FourierSource165WitnessA

import Migration.FourierSource165Specs
import Migration.FourierSource165ArithmeticPart000
import Migration.FourierSource165ArithmeticPart001
import Migration.FourierSource165ArithmeticPart002
import Migration.FourierSource165ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source165






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 50180184333259043963404288 203606296124185718724973376 35657483319407257=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17845091089358 51099361571207065781665792
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 50180184333259043963404288 165463704581451097495801344 41723312248539264=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14502080419152 3391884355857225773562464305152
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 50180184333259043963404288 192545245975391363992204288 47138461150554880=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16875644411104 217387782218196541146588918600171520
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 50180184333259043963404288 471604029073637416809313216 30075845166372992=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 41333775119578 23186501206540288
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 50180184333259043963404288 222950185041681724969766368 32255088879110944=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19540487873869 24866554973782016
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 50180184333259043963404288 235191621373176290867128672 31251039419839008=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20613389599201 24092498787827712
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 50180184333259043963404288 776531298075009149730587712 35088063388102592=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 68059151468646 1534525996995249700864
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 50180184333259043963404288 269973999549361762619319488 34994160222689472=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 23661894083954 1530419277085041229824
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 50180184333259043963404288 310316587004620290271051840 34811309713478592=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 27197723582470 1522422572996691492864
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source165

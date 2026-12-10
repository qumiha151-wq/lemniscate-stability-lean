import Migration.FourierPackedCounts
import Migration.FourierSource182Angle
import Migration.FourierSource182WitnessC
import Migration.FourierSource182WitnessB
import Migration.FourierSource182WitnessA

import Migration.FourierSource182Specs
import Migration.FourierSource182ArithmeticPart000
import Migration.FourierSource182ArithmeticPart001
import Migration.FourierSource182ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source182





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 175399449619334079522537472 636570083774534422372867968 95974401526616789=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15961651202976 29857920277947798941335552
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 175399449619334079522537472 504816773724130682512596688 110291456120323472=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12658008079516 1476994279788172872392288239616
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 175399449619334079522537472 563781158471039802771311408 128035768444571968=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14136508195556 73807595399304886441612297197584384
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 175399449619334079522537472 1445645345095882175349839052 76611818876413228=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 36248776607289 16897294695661568
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 175399449619334079522537472 655020192146103403582578984 75854075743330536=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16424277710238 16730168928239616
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 175399449619334079522537472 726330342780620487915750852 77210037139373248=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18212341241139 17029236090994688
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 175399449619334079522537472 2345928468506341343626436792 85419245657599064=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 58822889915594 810979616002370699264
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 175399449619334079522537472 720107457805481380145503688 85751762697431496=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18056305759766 814136568972413239296
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 175399449619334079522537472 1001124872942289155837945520 85712661575267664=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 25102665739140 813765338662503972864
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source182

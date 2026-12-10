import Migration.FourierPackedCounts
import Migration.FourierSource184Angle
import Migration.FourierSource184WitnessC
import Migration.FourierSource184WitnessB
import Migration.FourierSource184WitnessA

import Migration.FourierSource184Specs
import Migration.FourierSource184ArithmeticPart000
import Migration.FourierSource184ArithmeticPart001
import Migration.FourierSource184ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source184





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 1294360228428405576178860032 4718509007709492287794470136 662432290371251489=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16032802633442 27185105164063913076064256
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 1294360228428405576178860032 3766617013403909705036961264 800853863206146096=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12798413031108 1377171146662882079070436196352
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 1294360228428405576178860032 4211117655169956774152247232 930702692581387824=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14308761119504 67064196792036087937590008179851264
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 1294360228428405576178860032 10864285876678883262033149680 554173382199834964=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 36915252451460 16563043160817664
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 1294360228428405576178860032 4919936375134906225259655104 531217713685980940=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16717223331088 15876947905085440
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 1294360228428405576178860032 5492854410698873996168321236 554467685642320272=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18663914918267 16571839253839872
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 1294360228428405576178860032 17815459843334770282068564984 632500793426948136=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 60534323665698 792137663469173342208
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 1294360228428405576178860032 5465734631306230071526471320 625337244097401208=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18571765879290 783166105983358337024
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 1294360228428405576178860032 7791659572509419552099505808 630017935160165776=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 26474918222876 789028156624892592128
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source184

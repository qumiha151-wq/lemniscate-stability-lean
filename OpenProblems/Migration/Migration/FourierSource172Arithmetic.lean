import Migration.FourierPackedCounts
import Migration.FourierSource172Angle
import Migration.FourierSource172WitnessC
import Migration.FourierSource172WitnessB
import Migration.FourierSource172WitnessA

import Migration.FourierSource172Specs
import Migration.FourierSource172ArithmeticPart000
import Migration.FourierSource172ArithmeticPart001
import Migration.FourierSource172ArithmeticPart002
import Migration.FourierSource172ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source172






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 419924904042545030574899200 1615468710550852467490373200 284597178127553525=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16919469309484 42299230477457977319096320
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 419924904042545030574899200 1322203105539552329243197400 326493468839201016=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13847977815338 2389187959139841727009923268608
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 419924904042545030574899200 1561072361809972523201398800 359496211518044384=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16349753940156 129522160338701575994754731207557120
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 419924904042545030574899200 3774588762610927846058037300 246529021350818600=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 39532823079651 22711512183341056
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 419924904042545030574899200 1837306376473178450117132300 248343138858822300=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19242866572301 22878637950763008
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 419924904042545030574899200 1921868743782470712501286900 238031313023853900=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20128523081203 21928659904364544
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 419924904042545030574899200 6400866364706845171582782800 276101577300283440=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 67038910320236 1252335897921888190464
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 419924904042545030574899200 2379844582350794531979385000 269024989906109080=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24925092704950 1220238057282362933248
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 419924904042545030574899200 2734946775406729571971417600 269809264864928320=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 28644224259712 1223795355630218248192
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source172

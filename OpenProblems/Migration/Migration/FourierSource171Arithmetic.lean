import Migration.FourierPackedCounts
import Migration.FourierSource171Angle
import Migration.FourierSource171WitnessC
import Migration.FourierSource171WitnessB
import Migration.FourierSource171WitnessA

import Migration.FourierSource171Specs
import Migration.FourierSource171ArithmeticPart000
import Migration.FourierSource171ArithmeticPart001
import Migration.FourierSource171ArithmeticPart002
import Migration.FourierSource171ArithmeticPart003

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source171






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 372362227398167897309184000 1441957718083414586721088500 230473883307763125=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17031257857406 39438587588996631206297600
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 372362227398167897309184000 1179938719957297609491399000 274426525670819640=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13936497820644 2360431534470537865555519471616
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 372362227398167897309184000 1393811073145307639503665000 315076274271544592=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16462587975740 136221829574650792373527427439132672
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 372362227398167897309184000 3373238537395364545885095750 219367969109192250=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 39842011055137 22790677020540928
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, c_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 372362227398167897309184000 1651942597773373764533401500 227411179091968500=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 19511432267034 23626305857650688
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, b_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 372362227398167897309184000 1734954980823149115685155750 221569268683425750=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 20491908520497 23019375439118336
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, a_witnessAPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 372362227398167897309184000 5711575977419828915523339000 249725304948760200=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 67460593347284 1304104071951070265344
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, dc_witnessCPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 372362227398167897309184000 2147990819446746315740115000 250086112651931400=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 25370359381940 1305988265445171396608
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, db_witnessBPart002, addCounts]
  · decide +kernel





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 372362227398167897309184000 2474946206269632107171095500 250008769284203700=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 29232096401698 1305584366445777649664
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, da_witnessAPart002, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source171

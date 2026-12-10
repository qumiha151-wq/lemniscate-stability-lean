import Migration.FourierPackedCounts
import Migration.FourierSource180Angle
import Migration.FourierSource180WitnessC
import Migration.FourierSource180WitnessB
import Migration.FourierSource180WitnessA

import Migration.FourierSource180Specs
import Migration.FourierSource180ArithmeticPart000
import Migration.FourierSource180ArithmeticPart001
import Migration.FourierSource180ArithmeticPart002

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source180






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 138597461906692415120474112 502683448304517054876427104 75779392806902961=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15951411776168 30671719793864925075472384
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, v_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 138597461906692415120474112 397529984387192333472641736 89286064212679560=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12614627546862 1599239117146813203014924369920
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, w_anglePart003, addCounts]
  · decide +kernel






set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 138597461906692415120474112 445785142715216761815175752 99465666595295240=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 14145885246734 78839822866592415659638813402071040
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, j_anglePart003, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 138597461906692415120474112 1135847292270490315201545684 61041483539443836=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 36043295109403 17038032184016896
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 138597461906692415120474112 520563648119656621700742588 61325104268331288=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16518795545921 17117197021216768
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 138597461906692415120474112 565207505109963234032086188 63562556685110076=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 17935457559621 17741719625793536
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 138597461906692415120474112 1836207614301697048528569816 69120181196164296=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 58267491919722 853772063197645242368
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 138597461906692415120474112 580054960509233547176697672 68161617378080424=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18406604711374 841931888671055675392
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 138597461906692415120474112 760937182078687409487837024 69284687870113056=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24146453136808 855804048646705512448
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source180

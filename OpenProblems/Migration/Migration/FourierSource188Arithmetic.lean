import Migration.FourierPackedCounts
import Migration.FourierSource188Angle
import Migration.FourierSource188WitnessC
import Migration.FourierSource188WitnessB
import Migration.FourierSource188WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source188

def vSpec : Spec := ⟨1,41529,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart000 : packedCounts vSpec angleWidths anglePart000=(15761721178848,10270733705824482747219968) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart001 : packedCounts vSpec angleWidths anglePart001=(506896,10245333115695736998068224) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem v_anglePart002 : packedCounts vSpec angleWidths anglePart002=(4220,4144608693873539022848000) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_integer_certificate : pureFits vSpec angle 210001781837085923610722304 752604510060492699363446664 98373224825302017=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15761721689964 24660675515393758768136192
  · simp only [angleParts, packedCounts_append, v_anglePart000, v_anglePart001, v_anglePart002, addCounts]
  · decide +kernel

def wSpec : Spec := ⟨2,41529,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart000 : packedCounts wSpec angleWidths anglePart000=(12382651425458,464851888707466403116360925184) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart001 : packedCounts wSpec angleWidths anglePart001=(1011520,497776992924920152980522532864) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w_anglePart002 : packedCounts wSpec angleWidths anglePart002=(28720,259477592495565004566163357696) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_integer_certificate : pureFits wSpec angle 210001781837085923610722304 591257749344087070343766348 117389569740897436=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 12382652465698 1222106474127951560663046815744
  · simp only [angleParts, packedCounts_append, w_anglePart000, w_anglePart001, w_anglePart002, addCounts]
  · decide +kernel

def jSpec : Spec := ⟨3,41529,4096,144115188075855872,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart000 : packedCounts jSpec angleWidths anglePart000=(13516409056448,21570880298620964411400860223930368) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart001 : packedCounts jSpec angleWidths anglePart001=(3031796,23807796157188535084155292098756608) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem j_anglePart002 : packedCounts jSpec angleWidths anglePart002=(197520,13929470341298168314243547188428800) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_integer_certificate : pureFits jSpec angle 210001781837085923610722304 645393507524004100518157464 137177646087495136=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 13516412285764 59308146797107667809799699511115776
  · simp only [angleParts, packedCounts_append, j_anglePart000, j_anglePart001, j_anglePart002, addCounts]
  · decide +kernel

def cSpec : Spec := ⟨0,41529,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart000 : packedCounts cSpec witnessCWidths witnessCPart000=(34783516003489,7133631441010688) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem c_witnessCPart001 : packedCounts cSpec witnessCWidths witnessCPart001=(303733470,8400268836208640) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_integer_certificate : pureFits cSpec witnessC 210001781837085923610722304 1660888329720680166065039034 84324516757145316=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 34783819736959 15533900277219328
  · simp only [witnessCParts, packedCounts_append, c_witnessCPart000, c_witnessCPart001, addCounts]
  · decide +kernel

def bSpec : Spec := ⟨0,41529,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart000 : packedCounts bSpec witnessBWidths witnessBPart000=(15657917811349,6966505673588736) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b_witnessBPart001 : packedCounts bSpec witnessBWidths witnessBPart001=(138847442,8241939161808896) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_integer_certificate : pureFits bSpec witnessB 210001781837085923610722304 747654621239270938291175466 82557808308666054=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 15658056658791 15208444835397632
  · simp only [witnessBParts, packedCounts_append, b_witnessBPart000, b_witnessBPart001, addCounts]
  · decide +kernel

def aSpec : Spec := ⟨0,41529,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart000 : packedCounts aSpec witnessAWidths witnessAPart000=(18090396518681,6843360371277824) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem a_witnessAPart001 : packedCounts aSpec witnessAWidths witnessAPart001=(122920520,8743316464074752) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_integer_certificate : pureFits aSpec witnessA 210001781837085923610722304 863801987313911556689685126 84611010019060872=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 18090519439201 15586676835352576
  · simp only [witnessAParts, packedCounts_append, a_witnessAPart000, a_witnessAPart001, addCounts]
  · decide +kernel

def dcSpec : Spec := ⟨1,41529,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart000 : packedCounts dcSpec witnessCWidths witnessCPart000=(55416809998374,391992414364839706624) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dc_witnessCPart001 : packedCounts dcSpec witnessCWidths witnessCPart001=(631055116,327458101096620228608) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_integer_certificate : pureFits dcSpec witnessC 210001781837085923610722304 2646120575737899365343181740 94042204841730276=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 55417441053490 719450515461459935232
  · simp only [witnessCParts, packedCounts_append, dc_witnessCPart000, dc_witnessCPart001, addCounts]
  · decide +kernel

def dbSpec : Spec := ⟨1,41529,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart000 : packedCounts dbSpec witnessBWidths witnessBPart000=(16157693193220,364565545410711519232) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem db_witnessBPart001 : packedCounts dbSpec witnessBWidths witnessBPart001=(332329420,333558930479335342080) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_integer_certificate : pureFits dbSpec witnessB 210001781837085923610722304 771527573015990024074364640 91254594382446216=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 16158025522640 698124475890046861312
  · simp only [witnessBParts, packedCounts_append, db_witnessBPart000, db_witnessBPart001, addCounts]
  · decide +kernel

def daSpec : Spec := ⟨1,41529,4096,4398046511104,4398046511104⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart000 : packedCounts daSpec witnessAWidths witnessAPart000=(24926932796100,393677130061383204864) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem da_witnessAPart001 : packedCounts daSpec witnessAWidths witnessAPart001=(268538124,334520519368523120640) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_integer_certificate : pureFits daSpec witnessA 210001781837085923610722304 1190245870111272234870131424 95185577105368272=true := by
  apply pureFits_of_packedCounts _ _ _ _ _ _ 24927201334224 728197649429906325504
  · simp only [witnessAParts, packedCounts_append, da_witnessAPart000, da_witnessAPart001, addCounts]
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.Source188

import Migration.MomentScan00
import Migration.MomentScan01
import Migration.MomentScan02
import Migration.MomentScan03
import Migration.MomentScan04
import Migration.MomentScan05
import Migration.MomentScan06
import Migration.MomentScan07
import Migration.MomentScan08
import Migration.MomentScan09
import Migration.MomentScan10
import Migration.MomentRowBounds

namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open MigrationGeometry.RestartDuhamel Laurent
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def peakTotal (c : Count → ℕ) (ls : List (List Raw)) : ℕ :=
  (ls.map fun l => c (count l)).sum

theorem all_bands : ∀ l ∈ angleBins, Band 0 3698 l := by
  simp only [angleBins,List.forall_mem_cons]
  exact ⟨bandT0,bandT1,bandT2,bandT3,bandT4,bandT5,bandT6,bandT7,bandT8,bandT9,bandT10,by simp⟩

theorem raw_total : count angle = ⟨138347521122655733819,26503075887470858402815,7612131003183244538504615,2604741443367582793479952903,4060781160501141180,30466675257011988482678652,1073775157172595576807668751219434107355074,63625972809620573808,177542676798254587,3927466,115414⟩ := by
  simp only [angle,angleBins,List.flatten_cons,List.flatten_nil,count_append,count,countT0,countT1,countT2,countT3,countT4,countT5,countT6,countT7,countT8,countT9,countT10]
  decide +kernel

theorem vm_total : peakTotal Count.vm angleBins = 4061285780703041012 := by
  simp only [peakTotal,angleBins,List.map_cons,List.map_nil,countT0,countT1,countT2,countT3,countT4,countT5,countT6,countT7,countT8,countT9,countT10]
  decide +kernel

theorem fm_total : peakTotal Count.fm angleBins = 30574085137588432876857310 := by
  simp only [peakTotal,angleBins,List.map_cons,List.map_nil,countT0,countT1,countT2,countT3,countT4,countT5,countT6,countT7,countT8,countT9,countT10]
  decide +kernel

theorem pm_total : peakTotal Count.pm angleBins = 115414 := by
  simp only [peakTotal,angleBins,List.map_cons,List.map_nil,countT0,countT1,countT2,countT3,countT4,countT5,countT6,countT7,countT8,countT9,countT10]
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.raw_total

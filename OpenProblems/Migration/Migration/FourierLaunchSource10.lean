import Migration.FourierLaunchMass
import Migration.FourierEarly000Angle
import Migration.FourierIntegerLiteral
noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel.ExactInitial MigrationGeometry.RestartDuhamel.ExactInitial.Packed CrossRaw
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
private def blockC10P0 : Stats := ⟨47,1008806316530991104,radixInt% 192 "1,288230376151711744 5,144115188075855872 13,-144115188075855872 41,-144115188075855872 47,-288230376151711744"⟩
private theorem blockC10P0Ok : stats 192 false (project (-(2^56)) angleT10P0)=blockC10P0 := by decide +kernel
def rowC10 : Stats := ⟨47,1008806316530991104,radixInt% 192 "1,288230376151711744 5,144115188075855872 13,-144115188075855872 41,-144115188075855872 47,-288230376151711744"⟩
theorem rowC10Ok : stats 192 false (project (-(2^56)) angleT10)=rowC10 :=
  (raw_stat_join blockC10P0Ok (show stats 192 false (project (-(2^56)) [])=Stats.scalar 0 from rfl)).trans (by decide +kernel)
private def blockS10P0 : Stats := ⟨47,432345564227567616,radixInt% 192 "25,288230376151711744 41,144115188075855872"⟩
private theorem blockS10P0Ok : stats 192 true (project (-(2^56)) angleT10P0)=blockS10P0 := by decide +kernel
def rowS10 : Stats := ⟨47,432345564227567616,radixInt% 192 "25,288230376151711744 41,144115188075855872"⟩
theorem rowS10Ok : stats 192 true (project (-(2^56)) angleT10)=rowS10 :=
  (raw_stat_join blockS10P0Ok (show stats 192 true (project (-(2^56)) [])=Stats.scalar 0 from rfl)).trans (by decide +kernel)
end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000

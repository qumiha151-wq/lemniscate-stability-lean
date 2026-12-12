import Migration.FourierEarly000FieldV
import Migration.FourierEarly000FieldW
import Migration.FourierEarly000FieldH
import Migration.FourierResidualShift

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open CrossRaw FourierWitness FourierWitness.Radix
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def coeff : Coeff := ⟨29,664613997892457936451903530140172288,1829482070331282264417611623861323046377504199247181708993903913773039616,3898693828262593264051656991194340220233301929050214196736186758903704705344357494653970284544⟩
def residualWord := coeff.shiftWord (320*(10*29577+3697)) vWord wWord hWord
theorem residual_eq : coeff.word (place 320 (10*29577+3697)) vWord wWord hWord=residualWord := coeff.word_shift _ _ _ _ _

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000

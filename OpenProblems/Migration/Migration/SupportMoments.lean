import Migration.SupportRows

set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support

theorem conjugate_rows :
    conjTable.rows (-3584)=((tanTable.rows (-3584)).map reflectRow).reverse := by decide +kernel
theorem square_rows :
    squareTable.rows (-1536)=((squareTable.rows (-1536)).map reflectRow).reverse := by decide +kernel
theorem tangent_at_zero :
    moment false (-3584) tanTable=(-476438165996451,4478327397329999) := by decide +kernel
theorem tangent_mean_zero : moment true (-3584) tanTable=(0,0) := by decide +kernel
theorem height_mean_zero : moment true (-3584) heightTable=(0,0) := by decide +kernel

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Support

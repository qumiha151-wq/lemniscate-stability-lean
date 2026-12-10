import Migration.InitialMeanWitness

set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Certificate

theorem residual_mass : residual.mass=37576264867943962025571286323852600420554818805440 := by decide +kernel

theorem residual_energy :
    residual.energy=6040945263893380476028243149674027057860434196061664760599467265980355120965538292771304164711424 := by decide +kernel

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Certificate
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Certificate.residual_energy

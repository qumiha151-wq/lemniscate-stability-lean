import Migration.SecondGather

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sdigit11 : secondRead 11 = 289803224760225644085254091693692948458118530374848 := by decide +kernel
theorem sdigit12 : secondRead 12 = 363526121546544573464853648150078443064970151744 := by decide +kernel
theorem sdigit13 : secondRead 13 = 1062879718473496554133339767497728495450044288 := by decide +kernel
theorem sdigit14 : secondRead 14 = 5085759647193314962501552880900308060999320 := by decide +kernel
theorem sdigit15 : secondRead 15 = 32150692409439391689386369366499251182080 := by decide +kernel
theorem sdigit16 : secondRead 16 = 172610477074397962742577833680641313720 := by decide +kernel
theorem sdigit17 : secondRead 17 = 377917855117530650736470901468257600 := by decide +kernel
theorem sdigit18 : secondRead 18 = 616586689027014721657392459909712 := by decide +kernel
theorem sdigit19 : secondRead 19 = 5991851091034402063100448 := by decide +kernel
theorem sdigit20 : secondRead 20 = 8761087800157535728 := by decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput

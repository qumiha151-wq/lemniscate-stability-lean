import Migration.SecondNumbers0
import Migration.SecondNumbers1
import Migration.SecondNumbers2
import Migration.SecondNumbers3
import Migration.FirstVerified

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false


def secondDigitValue : ℕ → ℤ
  | 0 => 525349354662506202948473153583599971081195313293613391648
  | 1 => 461581378419864189264143698767025163786199548670298226432
  | 2 => 378321219485308556478589245680626906815055967373109883000
  | 3 => 355563074919897079986432710424669635470638734022543792160
  | 4 => 314179106625600323370405171227901366286289910576162985104
  | 5 => 280924264261306897317116774260350419088357511637296418080
  | 6 => 250323853464426536106459426287374332128942057907801624592
  | 7 => 224117467883482017821072053385239028100007186723987395392
  | 8 => 208723255136982236042525697720049932849031064897517636088
  | 9 => 162586758014865090006114679349257654325755299388464523744
  | 10 => 2683161602641216530703785048530098540230668710911090056
  | 11 => 289803224760225644085254091693692948458118530374848
  | 12 => 363526121546544573464853648150078443064970151744
  | 13 => 1062879718473496554133339767497728495450044288
  | 14 => 5085759647193314962501552880900308060999320
  | 15 => 32150692409439391689386369366499251182080
  | 16 => 172610477074397962742577833680641313720
  | 17 => 377917855117530650736470901468257600
  | 18 => 616586689027014721657392459909712
  | 19 => 5991851091034402063100448
  | 20 => 8761087800157535728
  | _ => 0

theorem second_exact_digit (k : ℕ) (hk : k≤20) : secondRead k=secondDigitValue k := by
  interval_cases k
  · exact sdigit0
  · exact sdigit1
  · exact sdigit2
  · exact sdigit3
  · exact sdigit4
  · exact sdigit5
  · exact sdigit6
  · exact sdigit7
  · exact sdigit8
  · exact sdigit9
  · exact sdigit10
  · exact sdigit11
  · exact sdigit12
  · exact sdigit13
  · exact sdigit14
  · exact sdigit15
  · exact sdigit16
  · exact sdigit17
  · exact sdigit18
  · exact sdigit19
  · exact sdigit20

theorem second_verified : QuadraticWords.secondEnergy := by
  apply second_of_digits (fun j => secondDigitValue j.natAbs)
  · intro j hj
    have h : j.natAbs≤20 := by
      have := Finset.mem_Icc.mp hj
      omega
    have e : secondRead j=secondRead j.natAbs := by
      rcases le_total 0 j with z|z
      · rw [Int.natCast_natAbs,abs_of_nonneg z]
      · rw [Int.natCast_natAbs,abs_of_nonpos z,second_even]
    rw [←second_exact_digit _ h,←e]
    exact second_word j
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.second_verified

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent PhysicalModes OneSided Quarter ExactInitial
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput

theorem solution_of_third_energy {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve) (e₃ : thirdEnergy) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Set.Icc (0:ℝ) duration) (s : Set.Icc (0:ℝ) (4*duration)),
        s.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z s-slice (archivePath i) t)‖≤budget (i+1) :=
  solution_of_last_energies D ab per start second_verified e₃

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.solution_of_third_energy

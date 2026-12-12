import Migration.ThirdNumbers0
import Migration.ThirdNumbers1
import Migration.ThirdNumbers2
import Migration.ThirdNumbers3
import Migration.SecondVerified

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false


def thirdDigitValue : ℕ → ℤ
  | 0 => 160648179911161585899241108769114061398468116107487743029411840
  | 1 => 156996643299280753829560255722466322669904861391918948923473920
  | 2 => 151096744858716392962920751545864679639532265640001918041137152
  | 3 => 148466730749153426307194615329560286241035436670294834218811392
  | 4 => 138390924535597232402620235880629864951577938028264317528416256
  | 5 => 138550122336141091103387824074918389590584536079164458015383552
  | 6 => 137140541946348556292570922001565058236054867280318649479331840
  | 7 => 103102120229519687243731841023602632528448009640125781966405632
  | 8 => 71606564223521856142169092052894633782837117667954875636604928
  | 9 => 6400048572751649901006782714707309545357877458494563046572032
  | 10 => 6241238138547566341320022336461271627138308829911597056
  | 11 => 57164866093705262080783934112367975198700550897664
  | 12 => 43461029154282404227555298727562639726788214784
  | 13 => 97339011140210731735582009753541502667964416
  | 14 => 299666907901795273462534211985329110491136
  | 15 => 1860351797621589185059311097105258029056
  | 16 => 10797476198439510810820017524279492608
  | 17 => 27733926020873431122343843018235904
  | 18 => 21658288346533213930290871951360
  | 19 => 404814162927913586327478272
  | 20 => 262450940725378400256
  | _ => 0

theorem third_exact_digit (k : ℕ) (hk : k≤20) : thirdRead k=thirdDigitValue k := by
  interval_cases k
  · exact tdigit0
  · exact tdigit1
  · exact tdigit2
  · exact tdigit3
  · exact tdigit4
  · exact tdigit5
  · exact tdigit6
  · exact tdigit7
  · exact tdigit8
  · exact tdigit9
  · exact tdigit10
  · exact tdigit11
  · exact tdigit12
  · exact tdigit13
  · exact tdigit14
  · exact tdigit15
  · exact tdigit16
  · exact tdigit17
  · exact tdigit18
  · exact tdigit19
  · exact tdigit20

theorem third_verified : QuadraticWords.thirdEnergy := by
  apply third_of_digits (fun j => thirdDigitValue j.natAbs)
  · intro j hj
    have h : j.natAbs≤20 := by
      have := Finset.mem_Icc.mp hj
      omega
    have e : thirdRead j=thirdRead j.natAbs := by
      rcases le_total 0 j with z|z
      · rw [Int.natCast_natAbs,abs_of_nonneg z]
      · rw [Int.natCast_natAbs,abs_of_nonpos z,third_even]
    rw [←third_exact_digit _ h,←e]
    exact third_word j
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.third_verified

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent PhysicalModes OneSided Quarter ExactInitial
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput

theorem solution_of_verified_energies {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Set.Icc (0:ℝ) duration) (s : Set.Icc (0:ℝ) (4*duration)),
        s.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z s-slice (archivePath i) t)‖≤budget (i+1) :=
  solution_of_third_energy D ab per start third_verified

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.solution_of_verified_energies

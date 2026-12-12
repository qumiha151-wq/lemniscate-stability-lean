import Migration.FirstNumbers0
import Migration.FirstNumbers1
import Migration.FirstNumbers2
import Migration.FirstNumbers3

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option Elab.async false


def digitValue : ℕ → ℤ
  | 0 => 667784977807998031418296576905223347989960
  | 1 => 624077733963093783234192116975796273890944
  | 2 => 605444678582898323100501872629741011806302
  | 3 => 593375628645494763831152273765052258765128
  | 4 => 571318114793863406118488424410454753538372
  | 5 => 559903200868897710081367602983423017573768
  | 6 => 539233137271036522295023829822534713205316
  | 7 => 524313225503614825304885163879129295091600
  | 8 => 514819143557202032026115387568644307904318
  | 9 => 472821799620557732862961690520665413597496
  | 10 => 192491839147299199617724061988029564148066
  | 11 => 10206293157686386997305830986063129904
  | 12 => 5741716305521889017364420348910928
  | 13 => 12291337496660302700701156468960
  | 14 => 45112408617682525576798542438
  | 15 => 236988782496727072441066304
  | 16 => 1141089752210695367884206
  | 17 => 2322324953239899741392
  | 18 => 3542424503013668948
  | 19 => 88166221546376
  | 20 => 2086897020
  | _ => 0

theorem exact_digit (k : ℕ) (hk : k≤20) : firstRead k=digitValue k := by
  interval_cases k
  · exact digit0
  · exact digit1
  · exact digit2
  · exact digit3
  · exact digit4
  · exact digit5
  · exact digit6
  · exact digit7
  · exact digit8
  · exact digit9
  · exact digit10
  · exact digit11
  · exact digit12
  · exact digit13
  · exact digit14
  · exact digit15
  · exact digit16
  · exact digit17
  · exact digit18
  · exact digit19
  · exact digit20

theorem first_verified : QuadraticWords.firstEnergy := by
  apply first_of_digits (fun j => digitValue j.natAbs)
  · intro j hj
    have h : j.natAbs≤20 := by
      have := Finset.mem_Icc.mp hj
      omega
    have e : firstRead j=firstRead j.natAbs := by
      rcases le_total 0 j with z|z
      · rw [Int.natCast_natAbs,abs_of_nonneg z]
      · rw [Int.natCast_natAbs,abs_of_nonpos z,first_even]
    rw [←exact_digit _ h,←e]
    exact first_word j
  · decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.first_verified

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.RestartDuhamel Laurent PhysicalModes OneSided Quarter ExactInitial
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput

theorem solution_of_last_energies {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (e₂ : secondEnergy) (e₃ : thirdEnergy) :
    ∃ z : Spectrum (4*duration),
      picard (by have := duration_pos; positivity) (initialModes D ab per) z=z ∧
      (∀ y, picard (show 0<4*duration by have := duration_pos; positivity)
        (initialModes D ab per) y=y → y=z) ∧
      ∀ i : ℕ, i<4 → ∀ (t : Set.Icc (0:ℝ) duration) (s : Set.Icc (0:ℝ) (4*duration)),
        s.val=(i:ℝ)*duration+t.val →
        ‖encode Kbound (slice z s-slice (archivePath i) t)‖≤budget (i+1) :=
  solution_of_three_energies D ab per start first_verified e₂ e₃

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.solution_of_last_energies

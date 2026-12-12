import Migration.QuadraticWordData
import Migration.QuadraticWordCost

namespace MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checkR0 : Checked 0 5400 3943976 (wordRow 33) :=
  inspection (j:=0) (xs:=words.getD 33 []) (by decide) (by decide +kernel)

theorem checkR1 : Checked 0 5400 7169804 (wordRow 34) :=
  inspection (j:=1) (xs:=words.getD 34 []) (by decide) (by decide +kernel)

theorem checkR2 : Checked 0 5400 6920664 (wordRow 35) :=
  inspection (j:=2) (xs:=words.getD 35 []) (by decide) (by decide +kernel)

theorem checkR3 : Checked 0 5400 6305152 (wordRow 36) :=
  inspection (j:=3) (xs:=words.getD 36 []) (by decide) (by decide +kernel)

theorem checkR4 : Checked 0 5400 5829256 (wordRow 37) :=
  inspection (j:=4) (xs:=words.getD 37 []) (by decide) (by decide +kernel)

theorem checkR5 : Checked 0 5400 5181748 (wordRow 38) :=
  inspection (j:=5) (xs:=words.getD 38 []) (by decide) (by decide +kernel)

theorem checkR6 : Checked 0 5400 3591152 (wordRow 39) :=
  inspection (j:=6) (xs:=words.getD 39 []) (by decide) (by decide +kernel)

theorem checkR7 : Checked 0 5400 2891384 (wordRow 40) :=
  inspection (j:=7) (xs:=words.getD 40 []) (by decide) (by decide +kernel)

theorem checkR8 : Checked 0 5400 1063048 (wordRow 41) :=
  inspection (j:=8) (xs:=words.getD 41 []) (by decide) (by decide +kernel)

theorem checkR9 : Checked 0 5400 67856 (wordRow 42) :=
  inspection (j:=9) (xs:=words.getD 42 []) (by decide) (by decide +kernel)

theorem checkR10 : Checked 0 5400 0 (wordRow 43) :=
  inspection (j:=10) (xs:=words.getD 43 []) (by decide) (by decide +kernel)

noncomputable def listR : List Raw := (wordRow 33 ++ (wordRow 34 ++ (wordRow 35 ++ (wordRow 36 ++ (wordRow 37 ++ (wordRow 38 ++ (wordRow 39 ++ (wordRow 40 ++ (wordRow 41 ++ (wordRow 42 ++ (wordRow 43 ++ [])))))))))))

theorem checkedR : Checked 0 5400 42964040 listR := by
  unfold listR
  have merged := (checked_join checkR0 (checked_join checkR1 (checked_join checkR2 (checked_join checkR3 (checked_join checkR4 (checked_join checkR5 (checked_join checkR6 (checked_join checkR7 (checked_join checkR8 (checked_join checkR9 (checked_join checkR10 (checked_nil 0 5400))))))))))))
  have h : (3943976 + (7169804 + (6920664 + (6305152 + (5829256 + (5181748 + (3591152 + (2891384 + (1063048 + (67856 + (0 + 0))))))))))) = 42964040 := by decide
  rw [h] at merged
  exact merged

end MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords.checkedR

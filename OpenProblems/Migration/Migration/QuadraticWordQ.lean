import Migration.QuadraticWordData
import Migration.QuadraticWordCost

namespace MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checkQ0 : Checked 1 5400 165986478653161073056 (wordRow 11) :=
  inspection (j:=0) (xs:=words.getD 11 []) (by decide) (by decide +kernel)

theorem checkQ1 : Checked 1 5400 483157244191043528 (wordRow 12) :=
  inspection (j:=1) (xs:=words.getD 12 []) (by decide) (by decide +kernel)

theorem checkQ2 : Checked 1 5400 1983913520359204 (wordRow 13) :=
  inspection (j:=2) (xs:=words.getD 13 []) (by decide) (by decide +kernel)

theorem checkQ3 : Checked 1 5400 25075622623672 (wordRow 14) :=
  inspection (j:=3) (xs:=words.getD 14 []) (by decide) (by decide +kernel)

theorem checkQ4 : Checked 1 5400 677414062192 (wordRow 15) :=
  inspection (j:=4) (xs:=words.getD 15 []) (by decide) (by decide +kernel)

theorem checkQ5 : Checked 1 5400 30795093708 (wordRow 16) :=
  inspection (j:=5) (xs:=words.getD 16 []) (by decide) (by decide +kernel)

theorem checkQ6 : Checked 1 5400 2048654324 (wordRow 17) :=
  inspection (j:=6) (xs:=words.getD 17 []) (by decide) (by decide +kernel)

theorem checkQ7 : Checked 1 5400 182855008 (wordRow 18) :=
  inspection (j:=7) (xs:=words.getD 18 []) (by decide) (by decide +kernel)

theorem checkQ8 : Checked 1 5400 18892228 (wordRow 19) :=
  inspection (j:=8) (xs:=words.getD 19 []) (by decide) (by decide +kernel)

theorem checkQ9 : Checked 1 5400 711908 (wordRow 20) :=
  inspection (j:=9) (xs:=words.getD 20 []) (by decide) (by decide +kernel)

theorem checkQ10 : Checked 1 5400 5448 (wordRow 21) :=
  inspection (j:=10) (xs:=words.getD 21 []) (by decide) (by decide +kernel)

noncomputable def listQ : List Raw := (wordRow 11 ++ (wordRow 12 ++ (wordRow 13 ++ (wordRow 14 ++ (wordRow 15 ++ (wordRow 16 ++ (wordRow 17 ++ (wordRow 18 ++ (wordRow 19 ++ (wordRow 20 ++ (wordRow 21 ++ [])))))))))))

theorem checkedQ : Checked 1 5400 166471645596955374276 listQ := by
  unfold listQ
  have merged := (checked_join checkQ0 (checked_join checkQ1 (checked_join checkQ2 (checked_join checkQ3 (checked_join checkQ4 (checked_join checkQ5 (checked_join checkQ6 (checked_join checkQ7 (checked_join checkQ8 (checked_join checkQ9 (checked_join checkQ10 (checked_nil 1 5400))))))))))))
  have h : (165986478653161073056 + (483157244191043528 + (1983913520359204 + (25075622623672 + (677414062192 + (30795093708 + (2048654324 + (182855008 + (18892228 + (711908 + (5448 + 0))))))))))) = 166471645596955374276 := by decide
  rw [h] at merged
  exact merged

end MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords.checkedQ

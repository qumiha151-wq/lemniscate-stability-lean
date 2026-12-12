import Migration.QuadraticWordData
import Migration.QuadraticWordCost

namespace MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checkU0 : Checked 0 5400 2410741146580875438024 (wordRow 0) :=
  inspection (j:=0) (xs:=words.getD 0 []) (by decide) (by decide +kernel)

theorem checkU1 : Checked 0 5400 2017037042536006760 (wordRow 1) :=
  inspection (j:=1) (xs:=words.getD 1 []) (by decide) (by decide +kernel)

theorem checkU2 : Checked 0 5400 14238186000660764 (wordRow 2) :=
  inspection (j:=2) (xs:=words.getD 2 []) (by decide) (by decide +kernel)

theorem checkU3 : Checked 0 5400 198257433269520 (wordRow 3) :=
  inspection (j:=3) (xs:=words.getD 3 []) (by decide) (by decide +kernel)

theorem checkU4 : Checked 0 5400 8343280466384 (wordRow 4) :=
  inspection (j:=4) (xs:=words.getD 4 []) (by decide) (by decide +kernel)

theorem checkU5 : Checked 0 5400 380209617652 (wordRow 5) :=
  inspection (j:=5) (xs:=words.getD 5 []) (by decide) (by decide +kernel)

theorem checkU6 : Checked 0 5400 23743229508 (wordRow 6) :=
  inspection (j:=6) (xs:=words.getD 6 []) (by decide) (by decide +kernel)

theorem checkU7 : Checked 0 5400 2361500996 (wordRow 7) :=
  inspection (j:=7) (xs:=words.getD 7 []) (by decide) (by decide +kernel)

theorem checkU8 : Checked 0 5400 275829736 (wordRow 8) :=
  inspection (j:=8) (xs:=words.getD 8 []) (by decide) (by decide +kernel)

theorem checkU9 : Checked 0 5400 12292668 (wordRow 9) :=
  inspection (j:=9) (xs:=words.getD 9 []) (by decide) (by decide +kernel)

theorem checkU10 : Checked 0 5400 32400 (wordRow 10) :=
  inspection (j:=10) (xs:=words.getD 10 []) (by decide) (by decide +kernel)

noncomputable def listU : List Raw := (wordRow 0 ++ (wordRow 1 ++ (wordRow 2 ++ (wordRow 3 ++ (wordRow 4 ++ (wordRow 5 ++ (wordRow 6 ++ (wordRow 7 ++ (wordRow 8 ++ (wordRow 9 ++ (wordRow 10 ++ [])))))))))))

theorem checkedU : Checked 0 5400 2412772628816728344412 listU := by
  unfold listU
  have merged := (checked_join checkU0 (checked_join checkU1 (checked_join checkU2 (checked_join checkU3 (checked_join checkU4 (checked_join checkU5 (checked_join checkU6 (checked_join checkU7 (checked_join checkU8 (checked_join checkU9 (checked_join checkU10 (checked_nil 0 5400))))))))))))
  have h : (2410741146580875438024 + (2017037042536006760 + (14238186000660764 + (198257433269520 + (8343280466384 + (380209617652 + (23743229508 + (2361500996 + (275829736 + (12292668 + (32400 + 0))))))))))) = 2412772628816728344412 := by decide
  rw [h] at merged
  exact merged

end MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords.checkedU

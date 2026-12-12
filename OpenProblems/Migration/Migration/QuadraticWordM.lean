import Migration.QuadraticWordData
import Migration.QuadraticWordCost

namespace MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

theorem checkM0 : Checked 0 0 22675349486078875834 (wordRow 22) :=
  inspection (j:=0) (xs:=words.getD 22 []) (by decide) (by decide +kernel)

theorem checkM1 : Checked 0 0 89650287412840488 (wordRow 23) :=
  inspection (j:=1) (xs:=words.getD 23 []) (by decide) (by decide +kernel)

theorem checkM2 : Checked 0 0 254790028903400 (wordRow 24) :=
  inspection (j:=2) (xs:=words.getD 24 []) (by decide) (by decide +kernel)

theorem checkM3 : Checked 0 0 1487340035332 (wordRow 25) :=
  inspection (j:=3) (xs:=words.getD 25 []) (by decide) (by decide +kernel)

theorem checkM4 : Checked 0 0 17212884456 (wordRow 26) :=
  inspection (j:=4) (xs:=words.getD 26 []) (by decide) (by decide +kernel)

theorem checkM5 : Checked 0 0 348169776 (wordRow 27) :=
  inspection (j:=5) (xs:=words.getD 27 []) (by decide) (by decide +kernel)

theorem checkM6 : Checked 0 0 10835100 (wordRow 28) :=
  inspection (j:=6) (xs:=words.getD 28 []) (by decide) (by decide +kernel)

theorem checkM7 : Checked 0 0 423592 (wordRow 29) :=
  inspection (j:=7) (xs:=words.getD 29 []) (by decide) (by decide +kernel)

theorem checkM8 : Checked 0 0 19404 (wordRow 30) :=
  inspection (j:=8) (xs:=words.getD 30 []) (by decide) (by decide +kernel)

theorem checkM9 : Checked 0 0 1500 (wordRow 31) :=
  inspection (j:=9) (xs:=words.getD 31 []) (by decide) (by decide +kernel)

theorem checkM10 : Checked 0 0 672 (wordRow 32) :=
  inspection (j:=10) (xs:=words.getD 32 []) (by decide) (by decide +kernel)

noncomputable def listM : List Raw := wordRow 22 ++ wordRow 23 ++ wordRow 24 ++ wordRow 25 ++ wordRow 26 ++ wordRow 27 ++ wordRow 28 ++ wordRow 29 ++ wordRow 30 ++ wordRow 31 ++ wordRow 32 ++ []

theorem checkedM : Checked 0 0 22765256068432989554 listM :=
  (checked_join checkM0 (checked_join checkM1 (checked_join checkM2 (checked_join checkM3 (checked_join checkM4 (checked_join checkM5 (checked_join checkM6 (checked_join checkM7 (checked_join checkM8 (checked_join checkM9 (checked_join checkM10 (checked_nil 0 0))))))))))))

end MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords.checkedM

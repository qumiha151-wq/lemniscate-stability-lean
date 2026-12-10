import Migration.InitialMeanExpr

namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Expr

/-- Shift directly by the radix bit width during proof reduction. -/
def bitPack (width:ℕ) : Expr→ℤ
  | scalar a=>a
  | add p q=>bitPack width p+bitPack width q
  | neg p=> -bitPack width p
  | mul p q=>bitPack width p*bitPack width q
  | shift n p=>bitPack width p <<< (width*n)

theorem bitPack_eq (width:ℕ) (e:Expr) : bitPack width e=pack ((2:ℤ)^width) e := by
  induction e <;> simp_all only [bitPack,pack,Int.shiftLeft_eq,←pow_mul]

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Expr

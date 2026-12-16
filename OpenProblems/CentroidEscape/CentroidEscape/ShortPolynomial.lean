import CentroidEscape.ShortRecover

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- A large argument and a bound on the sum of absolute coefficients. -/
structure Pack where
  value : ℤ
  height : ℕ

namespace Pack
def lit (c : ℤ) : Pack := ⟨c,c.natAbs⟩
def add (a b : Pack) : Pack := ⟨a.value+b.value,a.height+b.height⟩
def sub (a b : Pack) : Pack := ⟨a.value-b.value,a.height+b.height⟩
def mul (a b : Pack) : Pack := ⟨a.value*b.value,a.height*b.height⟩
def shift (a : Pack) : Pack := ⟨base*a.value,a.height⟩
instance : Add Pack := ⟨add⟩
instance : Sub Pack := ⟨sub⟩
instance : Mul Pack := ⟨mul⟩
def Represents (x : ℝ) (a : Pack) (v : ℝ) := Digits x a.value v a.height

namespace Represents
variable {x : ℝ} {a b : Pack} {r s : ℝ}
theorem number (c : ℤ) : Represents x (lit c) c := Digits.literal c
theorem add (p : Represents x a r) (q : Represents x b s) :
    Represents x (a+b) (r+s) := Digits.add p q
theorem sub (p : Represents x a r) (q : Represents x b s) :
    Represents x (a-b) (r-s) := Digits.sub p q
theorem mul (p : Represents x a r) (q : Represents x b s) :
    Represents x (a*b) (r*s) := Digits.mul p q
theorem shift (p : Represents x a r) : Represents x a.shift (x*r) := Digits.shift p
end Represents
end Pack

abbrev Row := List ℤ
namespace Row
def val : Row → ℝ → ℝ
  | [], _ => 0
  | a::r, x => a + x*val r x

def slope : Row → ℝ → ℝ
  | [], _ => 0
  | _::r, x => val r x + x*slope r x

def horner : Row → ℤ → ℤ
  | [], _ => 0
  | a::r, n => a + n*horner r n

/-- Simultaneous Horner recurrences for value and derivative. -/
def packed : Row → Pack × Pack
  | [] => (Pack.lit 0,Pack.lit 0)
  | a::r =>
    let w := packed r
    (Pack.lit a+w.1.shift,w.1+w.2.shift)

variable (r : Row)
theorem at_int (n : ℤ) : val r n = (horner r n:ℝ) := by
  induction r with
  | nil => simp [val,horner]
  | cons a l ih => simp [val,horner,ih]

theorem deriv (x : ℝ) : HasDerivAt (val r) (slope r x) x := by
  induction r with
  | nil => exact hasDerivAt_const x (0:ℝ)
  | cons a l ih =>
    have g := ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)
    rw [one_mul] at g
    rw [show val (a::l) = fun y => (a:ℝ)+y*val l y from funext fun y => by rw [val],slope]
    exact g

theorem represented (x : ℝ) :
    Pack.Represents x (packed r).1 (val r x) ∧
    Pack.Represents x (packed r).2 (slope r x) := by
  induction r with
  | nil =>
    have v : Pack.Represents x (Pack.lit 0) 0 := by
      simpa only [Int.cast_zero] using (Pack.Represents.number (x:=x) 0)
    exact ⟨v,v⟩
  | cons a l ih =>
    exact ⟨(Pack.Represents.number a).add ih.1.shift,ih.1.add ih.2.shift⟩

end Row

end CentroidEscape.Short
#print axioms CentroidEscape.Short.Row.deriv
#print axioms CentroidEscape.Short.Row.represented

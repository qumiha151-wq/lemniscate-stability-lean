import Migration.InitialMeanPacked

open Polynomial
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed

/-- Integer polynomial expressions. A shift has no effect on coefficient
height, which keeps the certified packing radix independent of the bandwidth. -/
inductive Expr where
  | scalar (a:ℤ)
  | add (p q:Expr)
  | neg (p:Expr)
  | mul (p q:Expr)
  | shift (n:ℕ) (p:Expr)
deriving Inhabited

namespace Expr
noncomputable def poly : Expr→ℤ[X]
  | scalar a => C a
  | add p q => p.poly+q.poly
  | neg p => -p.poly
  | mul p q => p.poly*q.poly
  | shift n p => p.poly*X^n

def pack (b:ℤ) : Expr→ℤ
  | scalar a => a
  | add p q => pack b p+pack b q
  | neg p => -pack b p
  | mul p q => pack b p*pack b q
  | shift n p => pack b p * b^n

def bounds : Expr→ℕ×ℕ
  | scalar a => (0,a.natAbs)
  | add p q => let (d,c):=p.bounds;let (e,h):=q.bounds;(max d e,c+h)
  | neg p => p.bounds
  | mul p q => let (d,c):=p.bounds;let (e,h):=q.bounds;(d+e,(d+e+1)*(c*h))
  | shift n p => let (d,c):=p.bounds;(d+n,c)

theorem pack_eq (e:Expr) (b:ℤ) : e.poly.eval b=pack b e := by
  induction e <;> simp_all [pack,poly]

theorem bounded (e:Expr) : Bound e.poly e.bounds.1 e.bounds.2 := by
  induction e with
  | scalar a =>
    refine ⟨by simp [poly,bounds],?_⟩
    intro j
    change ((C a).coeff j).natAbs≤a.natAbs
    rw [coeff_C]
    split <;> simp
  | add p q hp hq => exact hp.add hq
  | neg p hp => exact hp.neg
  | mul p q hp hq => exact hp.mul hq
  | shift n p hp =>
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.degree_le (natDegree_X_pow_le _)),?_⟩
    intro j
    rw [poly,coeff_mul_X_pow']
    split
    · exact hp.coeff_le _
    · exact Nat.zero_le _

theorem eq_zero_of_pack {b:ℤ} (hb:b≠0) (e:Expr) (h:e.bounds.2<b.natAbs)
    (value:pack b e=0) : e.poly=0 := by
  apply zero_of_packed_zero hb _ ((pack_eq e b).trans value)
  exact fun j=>(e.bounded.coeff_le j).trans_lt h

end Expr

/-- A balanced concatenation of integer coefficient pairs. The offset is an
explicit monomial shift shared by value, weighted value and error checks. -/
inductive Table where
  | entry (re im:ℤ)
  | join (skip:ℕ) (left right:Table)
deriving Inhabited

namespace Table
def project (f:ℤ→ℤ→ℤ→ℤ) (k:ℤ) : Table→Expr
  | entry re im=>.scalar (f k re im)
  | join skip left right=>.add (left.project f k) (.shift skip (right.project f (k+skip)))

def mass : Table→ℕ
  | entry re im=>re.natAbs+im.natAbs
  | join _ left right=>left.mass+right.mass

def energy : Table→ℕ
  | entry re im=>re.natAbs^2+im.natAbs^2
  | join _ left right=>left.energy+right.energy

end Table
end MigrationGeometry.RestartDuhamel.ExactInitial.Packed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Expr.eq_zero_of_pack

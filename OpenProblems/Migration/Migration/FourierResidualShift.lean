import Migration.FourierEarlySquareWord

namespace MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
open CrossRaw

def gaussianSquare (z : ℤ×ℤ) : ℤ×ℤ :=
  ((z.1+z.2)*(z.1-z.2),2*(z.1*z.2))

theorem gaussian_square_eq (z : ℤ×ℤ) : gaussianProduct z z=gaussianSquare z := by
  ext <;> simp only [gaussianSquare] <;> ring

def shiftPair (n : ℕ) (z : ℤ×ℤ) : ℤ×ℤ := (z.1 <<< n,z.2 <<< n)
def Coeff.shiftWord (m : Coeff) (n : ℕ) (v w h : ℤ×ℤ) :=
  add (gaussianScale m.quartic (gaussianSquare (gaussianSquare v)))
    (add (shiftPair (2*n) (add (gaussianScale m.gradient (gaussianSquare w))
      (gaussianScale m.witness (gaussianSquare h)))) ((-(m.constant:ℤ)) <<< (4*n),0))

theorem Coeff.word_shift (m : Coeff) (b k : ℕ) (v w h : ℤ×ℤ) :
    m.word (place b k) v w h=m.shiftWord (b*k) v w h := by
  have place_eq : place b k=(2:ℤ)^(b*k) := by simp [place,Nat.shiftLeft_eq]
  have h2 : (2:ℤ)^(2*(b*k))=((2:ℤ)^(b*k))^2 := by rw [Nat.mul_comm 2,pow_mul]
  have h4 : (2:ℤ)^(4*(b*k))=((2:ℤ)^(b*k))^4 := by rw [Nat.mul_comm 4,pow_mul]
  ext <;> simp only [Coeff.word,Coeff.shiftWord,gaussianSquare,add,shiftPair,
    Int.shiftLeft_eq,place_eq,h2,h4] <;> ring

end MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Coeff.word_shift

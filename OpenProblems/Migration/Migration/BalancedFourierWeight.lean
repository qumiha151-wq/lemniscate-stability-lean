import Migration.BalancedFourier
import Migration.RiccatiRadixGeometry

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open FourierWitness FourierWitness.Radix

def toComplex (z : ℤ×ℤ) : ℂ := (z.1:ℂ)+(z.2:ℂ)*Complex.I

@[simp] theorem toComplex_re (z : ℤ×ℤ) : (toComplex z).re=z.1 := by simp [toComplex]
@[simp] theorem toComplex_im (z : ℤ×ℤ) : (toComplex z).im=z.2 := by simp [toComplex]

/-- If the signed integer evaluation of a Gaussian Fourier polynomial is
known, its exact coefficient weight is obtained by the verified radix decoder. -/
theorem weight_from_packed {f : Poly} {bits d : ℕ} (positive : 0<bits)
    {S shift kLo : ℤ} (hg : Gaussian f) (fits : Fits f S shift kLo (2^d))
    (size : weight f<(offset bits:ℝ))
    (z : ℤ×ℤ)
    (packed : toComplex z=((radix bits:ℤ):ℂ)^shift*
        radixEval (radix bits) (by dsimp [radix]; positivity) S f) :
    weight f = ((norm bits d z.1+norm bits d z.2:ℕ):ℝ) := by
  let re:=digitRe f S shift kLo
  let im:=digitIm f S shift kLo
  have calcPack:=packed_eval hg fits (radix bits) (by dsimp [radix]; positivity)
  have ee:=calcPack.trans packed.symm
  let zr : ℤ := ∑i∈Finset.range (2^d),re i*(radix bits:ℤ)^i
  let zi : ℤ := ∑i∈Finset.range (2^d),im i*(radix bits:ℤ)^i
  change toComplex (zr,zi)=toComplex z at ee
  have eqR:=congrArg Complex.re ee
  have eqI:=congrArg Complex.im ee
  simp only [toComplex_re] at eqR
  simp only [toComplex_im] at eqI
  have er : z.1=∑i∈Finset.range (2^d),re i*(radix bits:ℤ)^i := by
    change z.1=zr
    exact_mod_cast eqR.symm
  have ei : z.2=∑i∈Finset.range (2^d),im i*(radix bits:ℤ)^i := by
    change z.2=zi
    exact_mod_cast eqI.symm
  have twice : radix bits=2*offset bits := by
    cases bits with
    | zero => omega
    | succ k => simp [radix,offset,pow_succ,Nat.mul_comm]
  have both (i : ℕ) (hi : i<2^d) : (re i).natAbs+(im i).natAbs<offset bits := by
    have h:=(digit_le_weight hg fits hi).trans_lt size
    exact_mod_cast h
  have valid (x : ℤ) (h : x.natAbs<offset bits) :
      0≤x+(offset bits:ℤ) ∧ x+(offset bits:ℤ)<(radix bits:ℤ) := by
    have h' : |x|<(offset bits:ℤ) := by
      rw [←Int.natCast_natAbs]
      exact_mod_cast h
    obtain ⟨hl,hr⟩:=abs_lt.mp h'
    rw [twice]
    push_cast
    omega
  rw [norm_eq_sum _ _ positive _ re er (fun i hi=>valid _ (by have := both i hi; omega)),
    norm_eq_sum _ _ positive _ im ei (fun i hi=>valid _ (by have := both i hi; omega)),
    ←Finset.sum_add_distrib]
  exact weight_eq_digit_sum hg fits

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.weight_from_packed

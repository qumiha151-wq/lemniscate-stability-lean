import Migration.CrossRawPackLaw
import Migration.BalancedFourierWeight
import Migration.FourierSource226Boxes

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
open FourierWitness FourierWitness.Radix

@[simp] theorem toComplex_zero : toComplex 0=0 := by simp [toComplex]
@[simp] theorem toComplex_add (u v : ℤ×ℤ) : toComplex (u+v)=toComplex u+toComplex v := by
  simp [toComplex,add_mul]; ring

theorem place_complex (bits n : ℕ) : (place bits n:ℂ)=((radix bits:ℤ):ℂ)^n := by
  simp [place,radix,Nat.shiftLeft_eq,pow_mul]

private theorem mode_places (bits S T K : ℕ) (z : Mode)
    (hx : 0≤z.space+K) (ht : 0≤z.time+T) :
    (place bits (z.space+K).toNat:ℂ)*(place bits ((z.time+T).toNat*S):ℂ)=
      ((radix bits:ℤ):ℂ)^((T:ℤ)*S+K)*((radix bits:ℤ):ℂ)^(z.time*S+z.space) := by
  let B : ℂ:=(radix bits:ℤ)
  have pos : (0:ℕ)<radix bits := by dsimp [radix]; positivity
  have bn : B≠0 := by dsimp [B]; exact_mod_cast pos.ne'
  rw [place_complex,place_complex,←pow_add,←zpow_add₀ bn]
  have idx : (((z.space+K).toNat+(z.time+T).toNat*S:ℕ):ℤ)=
      (T*S+K)+(z.time*S+z.space) := by
    push_cast
    rw [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg ht]
    ring
  rw [←idx,zpow_natCast]

theorem packedEntry_eval (bits S T K : ℕ) (z : Mode) (hx : 0≤z.space+K) (ht : 0≤z.time+T) :
    toComplex (packedEntry bits S T K z)=
      ((radix bits:ℤ):ℂ)^((T:ℤ)*S+K)*radixEval (radix bits) (by dsimp [radix]; positivity) S z.monomial := by
  rw [Mode.monomial,radixEval_single]
  change _ = _*((⟨(z.re:ℝ),(z.im:ℝ)⟩:ℂ)*((radix bits:ℤ):ℂ)^(z.time*S+z.space))
  have coeff : (⟨(z.re:ℝ),(z.im:ℝ)⟩:ℂ)=(z.re:ℂ)+(z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  rw [coeff]
  simp only [toComplex,packedEntry,Int.cast_mul]
  rw [mode_places bits S T K z hx ht]
  ring

private theorem signed_lower (bitsT bitsK : ℕ) (s : Spec) (l : List Raw)
    (bound : ∀a∈l,a.time≤bitsT ∧ a.space≤bitsK) :
    ∀z∈signedModes s l,0≤z.space+bitsK ∧ 0≤z.time+bitsT := by
  intro z hz
  obtain ⟨a,ha,hz'⟩:=List.mem_flatMap.mp hz
  have hh:=bound a ha
  have h:=raw_mode_box a (a.roundedPair s) hh.1 hh.2 z hz'
  simp only [InBox] at h
  omega

/-- The fast packed evaluation of a raw quadrant is the shifted character
evaluation of its genuine Gaussian Fourier polynomial. -/
theorem fieldPack_eval (bits S T K : ℕ) (s : Spec) (l : List Raw)
    (bound : ∀a∈l,a.time≤T ∧ a.space≤K) :
    toComplex (fieldPack bits S T K s l)=
      ((radix bits:ℤ):ℂ)^((T:ℤ)*S+K)*radixEval (radix bits) (by dsimp [radix]; positivity) S (centerPoly s l) := by
  rw [fieldPack_signed bits S T K s l bound]
  have ll:=signed_lower T K s l bound
  change _ = _*radixEval _ _ _ (modesPoly (signedModes s l))
  generalize signedModes s l=L at ll ⊢
  induction L with
  | nil => simp [modesPoly]
  | cons z L ih =>
    have hz:=ll z (by simp)
    have tail:=ih (fun q hq=>ll q (List.mem_cons_of_mem _ hq))
    change toComplex (packedEntry _ _ _ _ z+((L.map (packedEntry bits S T K)).sum))=
      _*radixEval _ _ _ (z.monomial+modesPoly L)
    rw [toComplex_add,packedEntry_eval bits S T K z hz.1 hz.2,tail,map_add,mul_add]

end MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CrossRaw.fieldPack_eval

import SolitonClassification.RationalSeamMotion
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
open Set Complex SolitonClassification.Rotating ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

/-- Every noncentral point has q distinct rotated copies in physical space. -/
theorem nonzero_rotation_orbit_injective {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) {p q : ℕ} (cop : p.Coprime q)
    (hol : (q:ℝ)*(2*δ)=(p:ℝ)*(2*Real.pi)) {s : ℝ} (nz : Geometry.plotted u s≠0) :
    Function.Injective (fun j : Fin q=>Geometry.plotted u (s+(j.val:ℝ)*(2*u 2))) := by
  intro i j eq
  have A (k : Fin q) : Geometry.plotted u (s+(k.val:ℝ)*(2*u 2))=
      phase ((k.val:ℝ)*(2*δ))*Geometry.plotted u s := by
    simpa only [Int.cast_natCast] using plotted_int_shift hu root (k.val:ℤ) s
  change Geometry.plotted u (s+(i.val:ℝ)*(2*u 2))=Geometry.plotted u (s+(j.val:ℝ)*(2*u 2)) at eq
  rw [A,A] at eq
  have peq:=(mul_left_inj' nz).mp eq
  let n:=(i.val:ℤ)-(j.val:ℤ)
  have phaseOne : phase ((n:ℝ)*(2*δ))=1 := by
    rw [show (n:ℝ)*(2*δ)=(i.val:ℝ)*(2*δ)+ -((j.val:ℝ)*(2*δ)) by dsimp [n];push_cast;ring,
      phase_add,peq,←phase_add,add_neg_cancel]
    simp [phase]
  obtain ⟨m,e⟩:=Complex.exp_eq_one_iff.mp phaseOne
  have angle : (n:ℝ)*(2*δ)=(m:ℝ)*(2*Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im e
  have rel : (n:ℝ)*(p:ℝ)=(q:ℝ)*(m:ℝ) := by
    apply (mul_left_inj' (show 2*Real.pi≠0 by positivity)).mp
    calc (n:ℝ)*(p:ℝ)*(2*Real.pi)=(n:ℝ)*((p:ℝ)*(2*Real.pi)) := by ring
      _=(q:ℝ)*((n:ℝ)*(2*δ)) := by rw [←hol];ring
      _=(q:ℝ)*(m:ℝ)*(2*Real.pi) := by rw [angle];ring
  have eqZ : n*(p:ℤ)=(q:ℤ)*m := by exact_mod_cast rel
  have dvd : (q:ℤ)∣n := cop.symm.isCoprime.dvd_of_dvd_mul_right ⟨m,eqZ⟩
  obtain ⟨b,hb⟩:=dvd
  have il : (i.val:ℤ)<q := by exact_mod_cast i.isLt
  have jl : (j.val:ℤ)<q := by exact_mod_cast j.isLt
  change (i.val:ℤ)-(j.val:ℤ)=(q:ℤ)*b at hb
  have zero : b=0 := by
    rcases lt_trichotomy b 0 with lt|e|gt
    · have bound:=mul_le_mul_of_nonneg_left (show b≤ -1 by omega) (Int.natCast_nonneg q)
      omega
    · exact e
    · have bound:=mul_le_mul_of_nonneg_left (show (1:ℤ)≤b by omega) (Int.natCast_nonneg q)
      omega
  rw [zero,mul_zero,sub_eq_zero] at hb
  apply Fin.ext
  exact_mod_cast hb

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.nonzero_rotation_orbit_injective

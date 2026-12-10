import Migration.FourierZeroInput
import Migration.RiccatiRawWidthTransfer

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input
open FourierWitness

def SourceArrays.realZero (a : SourceArrays) :=
  fourZeroInputs a.angle a.witnessC a.witnessB a.witnessA

theorem SourceArrays.zero_input (s : SourceArrays) (h : s.realZero=true) (k : FieldIndex) :
    zeroInput (s.raw k)=true := by
  change fourZeroInputs s.angle s.witnessC s.witnessB s.witnessA=true at h
  simp only [fourZeroInputs,Bool.and_eq_true] at h
  cases k <;> first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2

theorem CertifiedSource.zero_modes (s : CertifiedSource) (h : s.arrays.realZero=true) :
    ∀ k, ∀ a∈s.arrays.raw k, a.space=0 → a.im=0 :=
  fun k => (zeroInput_iff _).mp (s.arrays.zero_input h k)

theorem CertifiedSource.field_character (s : CertifiedSource) (h : s.arrays.realZero=true)
    (k : FieldIndex) (t x : ℝ) :
    eval t x (s.poly k)=(((F:ℝ)*(s.arrays.value k t x).center:ℝ):ℂ) := by
  have ⟨hd,hf,_,_,_⟩:=of_decide_eq_true (show decide _=true from s.valid k)
  exact centerPoly_eval _ _ t x hd hf (s.zero_modes h k)

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.field_character

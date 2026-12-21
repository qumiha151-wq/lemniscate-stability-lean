import LengthGrowth.TwoEnds.TimeAddition

/-! # Addition of nonlocal reference laws and preservation of signed matching -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {K : ArmModel a}

variable {Y Z : Fields} {F G U V : Forcing} {L : ℝ → ℝ}

theorem reference_add (h : ArmReference K l F Y) (k : ArmReference K l G Z) :
    ArmReference K l (F+G) (Y+Z) := by
  filter_upwards [h,k,add_reads Y.2 Z.2,add_reads F G,field_sum Y.1 Z.1,
    ae_all_iff.mpr (fun i => add_reads (Y.1 i) (Z.1 i))] with t y z e f s a
  filter_upwards [y,z,e,f,ae_all_iff.mpr a,
    Lp.coeFn_add (K.T (lowField Y.1 t)) (K.T (lowField Z.1 t))] with x u v i j r b hx
  have g : (fun i => (Y+Z).1 i t x) = (fun i => Y.1 i t x) + (fun i => Z.1 i t x) :=
    funext r
  rw [g,applyJet_add,Prod.fst_add,Prod.snd_add,i,s,map_add,b,Pi.add_apply,j,
    Complex.add_re (F t x),← u hx,← v hx,← Complex.add_re]
  congr 1
  ring

theorem paired_add {P : PairFields} (h : Paired l m w η P) (k : ArmRegular l w η Z)
    (o : ∀ᵐ t ∂half, ∀ i, boundary (sectionJet Z.1 t) i = 0) :
    Paired l m w η (P.1+Z,P.2) := by
  refine ⟨regular_add h.right k,h.left,?_⟩
  filter_upwards [h.center,o,section_sum P.1.1 Z.1] with t x e s
  change MatchFour (sectionJet (P.1.1+Z.1) t) (sectionJet P.2.1 t)
  rw [s]
  constructor
  · rw [boundary_add,e,add_zero,x.value]
  · rw [boundary_add,e,add_zero,x.slope]
  · rw [boundary_add,e,add_zero,x.second]
  · rw [boundary_add,e,add_zero,x.third]

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.reference_add
#print axioms LengthGrowth.TwoEnds.Closing.paired_add

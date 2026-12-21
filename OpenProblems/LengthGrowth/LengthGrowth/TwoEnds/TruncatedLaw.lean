import LengthGrowth.TwoEnds.LoadDifference

/-! # The physical truncated equation and its exact load shift from the cut reference -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Cut
variable {M : ArmModel a}

def TruncatedArm (a : Profile) (l : ℝ) (g : Forcing) (Y : Fields) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < lengthAt l a.w t →
    (Y.2 t x - (applyJet (-a.w) (fun i => Y.1 i t x) +
      exactPart a (lengthAt l a.w t) (lowField Y.1 t) x)).re = (g t x).re

def TruncatedLaw (a : Profile) (l m : ℝ) (g : Loads) (Y : PairFields) : Prop :=
  TruncatedArm a l g.1 Y.1 ∧ TruncatedArm a m g.2 Y.2

theorem shift_arm {Y : Fields} {g : Forcing} {T : Fields →L[ℝ] Forcing}
    (p : Applied (changeRow a) (lengthAt l a.w) T)
    (k : ArmReference M l g Y) : TruncatedArm a l (g - T Y) Y := by
  filter_upwards [p Y,k,Lp.coeFn_sub g (T Y)] with t ht he e
  filter_upwards [ht,he,M.formula (lowField Y.1 t),Lp.coeFn_sub (g t) (T Y t)]
    with x hd hk hm hx b
  have j := hk b
  rw [e,Pi.sub_apply,hx,Pi.sub_apply,hd b,changeRow,← hm,Complex.sub_re (g t x),← j,
    ← Complex.sub_re]
  congr 1
  ring

theorem shift_pair {Y : PairFields} {g : Loads} {T U : Fields →L[ℝ] Forcing}
    (p : Applied (changeRow a) (lengthAt l a.w) T)
    (q : Applied (changeRow a) (lengthAt m a.w) U) (k : ReferenceLaw M l m g Y) :
    TruncatedLaw a l m (g - T.prodMap U Y) Y :=
  ⟨shift_arm p k.1,shift_arm q k.2⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.shift_arm
#print axioms LengthGrowth.TwoEnds.shift_pair

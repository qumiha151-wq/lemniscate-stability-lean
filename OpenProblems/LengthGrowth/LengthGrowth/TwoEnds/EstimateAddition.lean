import LengthGrowth.TwoEnds.ReferenceAddition

/-! # Adding strong traces, spatial norms and rates -/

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

theorem follows_add {u v : ℝ → LowJet} (h : Follows Y u) (k : Follows Z v) :
    Follows (Y+Z) (u+v) := by
  refine ⟨h.1.add k.1,?_⟩
  filter_upwards [h.2,k.2,field_sum Y.1 Z.1] with t e f s
  have r : u t + v t = lowField (Y.1+Z.1) t :=
    (congrArg₂ (· + ·) (show u t = lowField Y.1 t from funext e)
      (show v t = lowField Z.1 t from funext f)).trans s.symm
  exact fun i => congrFun r i

theorem estimate_add (h : Estimate Y A) (k : Estimate Z B) : Estimate (Y+Z) (A+B) := by
  obtain ⟨u,cu,eu,bu⟩ := h
  obtain ⟨v,cv,ev,bv⟩ := k
  have r := follows_add (Y := Y) (Z := Z) (u := u) (v := v) ⟨cu,eu⟩ ⟨cv,ev⟩
  refine ⟨u+v,r.1,r.2,fun t i => ?_⟩
  change ‖Y.1 i+Z.1 i‖ + ‖Y.2+Z.2‖ + ‖u t+v t‖ ≤ _
  linarith only [norm_add_le (Y.1 i) (Z.1 i),norm_add_le Y.2 Z.2,
    norm_add_le (u t) (v t),bu t i,bv t i]

theorem bound_add {P : PairFields} (h : PairBound P A) (k : Estimate Z B) (b : 0 ≤ B) :
    PairBound (P.1+Z,P.2) (A+B) :=
  ⟨estimate_add h.1 k,improve_bound h.2 (le_add_of_nonneg_right b)⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.follows_add
#print axioms LengthGrowth.TwoEnds.Closing.estimate_add
#print axioms LengthGrowth.TwoEnds.Closing.bound_add

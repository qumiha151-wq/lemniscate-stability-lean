import LengthGrowth.TwoEnds.AssembledBound

/-! # A uniform constrained inverse on the paired reference equation -/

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

variable {P Q : Loads → PairFields → Prop}

theorem reference_of_system (h : Matching.Front a) (k : η < 1/8)
    (r : UniformSystem K η) : UniformConstrained a η (ReferenceLaw K) := by
  obtain ⟨L,C,D,M,N,s,c,d,b,e,u⟩ := r
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have hu : a.w ≤ 1 := by linarith [h.freq.2]
  have v := PulseRows.factor_nn d b e k
  refine ⟨L,System.cost C D M N (PulseRows.factor D M N k),s,
    System.cost_nn c d b e,fun l m hl hm q n => ?_⟩
  obtain ⟨U⟩ := u l m hl hm q n
  obtain ⟨J⟩ := correction U.right U.pulse K U.source (s.trans hl) hw hu d b e k
  exact ⟨U.constrained J (by linarith) (by linarith) c d b e v⟩

theorem constrained_reference (K : ArmModel a) (h : Matching.Front a) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ UniformConstrained a η (ReferenceLaw K) := by
  obtain ⟨η,r,s,k,v⟩ := uniform_closing K h e
  exact ⟨η,r,s,k,reference_of_system h k v⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.reference_of_system
#print axioms LengthGrowth.TwoEnds.Closing.constrained_reference

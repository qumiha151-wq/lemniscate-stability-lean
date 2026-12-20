import SolitonClassification.Gap.CubicWaves

/-! # Periodic antiderivative of the mean minus the instantaneous wave -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

def osc (P : Wave) := avg P • (1:Wave)-P
def reverseP (P : Wave) := integral (osc P)

theorem osc_add (P Q : Wave) : osc (P+Q)=osc P+osc Q := by
  rw [osc,osc,osc,map_add,add_smul]
  abel

theorem osc_scale (x : ℝ) (P : Wave) : osc (x • P)=x • osc P := by
  rw [osc,osc,map_smul,smul_eq_mul,mul_smul,smul_sub]

theorem reverseP_d (P : Wave) : Diff (reverseP P) (osc P) :=
  integral_diff (by rw [osc,map_sub,avg_const,sub_self])

theorem reverseP_add (P Q : Wave) : reverseP (P+Q)=reverseP P+reverseP Q := by
  rw [reverseP,reverseP,reverseP,osc_add,integral_add]

theorem reverseP_scale (x : ℝ) (P : Wave) : reverseP (x • P)=x • reverseP P := by
  rw [reverseP,reverseP,osc_scale,integral_scale]

theorem at_osc (P : Wave) (t : ℝ) : atPhase (osc P) t=avg P-atPhase P t := by
  rw [osc,at_sub,at_scale,at_1,mul_one]

def sampled (F : ℝ → ℝ → Wave) (s : Support) (t : ℝ) := s.A.sample F t
def averaged (F : ℝ → ℝ → Wave) (s : Support) (t : ℝ) := avg (F (s.A.x t) (s.A.y t))
def reverseSample (F : ℝ → ℝ → Wave) (s : Support) :=
  s.A.sample (fun x y => reverseP (F x y))

theorem Degree.size {F : ℝ → ℝ → Wave} {n : ℕ} (h : Degree n F) :
    Size n (sampled F) ∧ Size n (reverseSample F) := by
  induction h with
  | term c P =>
    refine ⟨c.size.mul (Size.wave P),?_⟩
    unfold reverseSample Arc.sample
    simp only [reverseP_scale]
    exact c.size.mul (Size.wave (reverseP P))
  | add _ _ a b =>
    refine ⟨a.1.add b.1,?_⟩
    unfold reverseSample Arc.sample
    simp only [reverseP_add]
    exact a.2.add b.2

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.reverseP_d
#print axioms ClosedSimilarity.Limits.Selected.Gap.Degree.size

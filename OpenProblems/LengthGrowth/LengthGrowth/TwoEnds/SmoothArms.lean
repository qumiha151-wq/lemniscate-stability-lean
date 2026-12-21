import LengthGrowth.TwoEnds.FreeAction

/-! # An arbitrary smooth H4 function belongs to the transmission domain -/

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

open Quarter Matching

variable {v : ℝ → ℝ}

def SquareLine (v : ℝ → ℝ) : Prop :=
  ∀ i : Fin 5, MemLp (fun s => Complex.ofReal (iteratedDeriv i.val v s)) 2 volume

theorem SquareLine.pos (h : SquareLine v) : SquareJets v :=
  fun i => (h i).restrict _

theorem reflected_jet (v : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    Complex.ofReal (iteratedDeriv n (reverseV v) s) =
      (-1:ℂ)^n * Complex.ofReal (iteratedDeriv n v (-s)) := by
  unfold reverseV
  rw [iteratedDeriv_comp_neg,smul_eq_mul]
  push_cast
  rfl

theorem SquareLine.neg (h : SquareLine v) : SquareJets (reverseV v) := by
  intro i
  have e := ((h i).comp_measurePreserving (Measure.measurePreserving_neg volume)).restrict (Ioi 0)
  simpa only [reflected_jet,Pi.smul_apply,smul_eq_mul,Function.comp_def] using!
    (e.const_smul ((-1:ℂ)^i.val))

def SquareLine.right (h : SquareLine v) := ofRealJet v h.pos
def SquareLine.left (h : SquareLine v) := ofRealJet (reverseV v) h.neg

theorem SquareLine.read (h : SquareLine v) (i : Fin 5) :
    lineField h.right h.left i =ᵐ[volume] fun s => Complex.ofReal (iteratedDeriv i.val v s) := by
  apply both_sides
  · filter_upwards [half_pos,ofRealJet_ae v h.pos i] with s p e
    rw [lineField_pos _ _ _ p]
    exact e
  · filter_upwards [half_pos,ofRealJet_ae (reverseV v) h.neg i] with s p e
    rw [lineField_neg _ _ _ p,SquareLine.left,e,reflected_jet,← mul_assoc,← mul_pow,
      neg_mul_neg,one_mul,one_pow,one_mul]

theorem classical_compatible (h : ContDiff ℝ 4 v) (m : SquareJets v) :
    Compatible (ofRealJet v m) := by
  intro i
  filter_upwards [half_pos,ofRealJet_ae v m i.castSucc] with s hs he
  exact (ofRealJet_rep v h m i s hs.le).trans he.symm

theorem SquareLine.transmits (h : SquareLine v) (c : ContDiff ℝ 4 v) :
    Transmits h.right h.left := by
  have e (i : Fin 4) : boundary h.left i = (-1:ℂ)^i.val * boundary h.right i := by
    rw [SquareLine.left,SquareLine.right,boundary,boundary,
      ofRealJet_rep _ (reverseV_smooth c) h.neg i 0 le_rfl,ofRealJet_rep _ c h.pos i 0 le_rfl,
      reflected_jet,neg_zero]
  refine ⟨classical_compatible c h.pos,classical_compatible (reverseV_smooth c) h.neg,?_,?_,?_,?_⟩
  all_goals norm_num [e]

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.SquareLine.neg
#print axioms LengthGrowth.TwoEnds.SquareLine.read
#print axioms LengthGrowth.TwoEnds.SquareLine.transmits

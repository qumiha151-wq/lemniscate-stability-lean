import LengthGrowth.TwoEnds.IndependentArm

/-! # Orientation of the static field errors and of the two independent length equations -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {i : ℝ}

namespace ArmInput
variable (P : ArmInput a l η A) (Q : ArmInput a m η A)

def fields : Loads := (P.g,-Q.g)

def rates : Speeds := (P.b,Q.b)

theorem real : Edge.realLoad P.g = P.g := by
  apply Edge.realLoad_eq
  filter_upwards [P.field] with t ht
  apply half_real.mpr
  filter_upwards [ht] with x hx
  rw [hx,weightedField,Complex.ofReal_re]

theorem real_pair : RealPair (P.fields Q) := by
  refine ⟨P.real,?_⟩
  change Edge.realLoad (-Q.g) = -Q.g
  rw [map_neg,Q.real]

theorem fields_bound : ‖P.fields Q‖ ≤ A := by
  rw [fields,Prod.norm_def,norm_neg]
  exact max_le P.g_size Q.g_size

theorem rates_bound : ‖P.rates Q‖ ≤ A := by
  rw [rates,Prod.norm_def]
  exact max_le P.b_size Q.b_size

theorem field_eq (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half,
      let F := lineError a (lengthAt m a.w t) (lengthAt l a.w t)
      (P.fields Q).1 t x = Complex.ofReal (exp (η*t) * F x) ∧
      (P.fields Q).2 t x = Complex.ofReal (exp (η*t) * F (-x)) := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  filter_upwards [P.field,Q.field,Lp.coeFn_neg Q.g] with t ht hu z
  filter_upwards [ht,hu,Lp.coeFn_neg (Q.g t),half_pos] with x e f j hx
  have p := hl.trans (length_min hw l t)
  have q := hm.trans (length_min hw m t)
  simp only [fields,z,Pi.neg_apply,j,e,f,line_right h q p hx.le,line_left h q p hx.le,
    weightedField,staticField,mul_neg,Complex.ofReal_neg,and_self]

theorem rates_eq (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    ∀ᵐ t ∂half,
      let l' := lengthAt l a.w t
      let m' := lengthAt m a.w t
      let K := joinedCut a m' l'
      fade η t • traceSpeed (P.rates Q) t =
        (-anchoredG K l' - a.w,anchoredG K (-m') - a.w) := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  filter_upwards [P.rate,Q.rate,half_pos] with t p q ht
  have b : fade η t * exp ((η/2)*t) = 1 := by
    rw [fade,max_eq_left ht.le,← exp_add,neg_mul,neg_add_cancel,exp_zero]
  obtain ⟨x,y⟩ := signed_speed h (hm.trans (length_min hw m t)) (hl.trans (length_min hw l t))
  dsimp only [traceSpeed,rates,Prod.smul_mk,smul_eq_mul]
  rw [p,q,weightedRate,weightedRate,← mul_assoc,← mul_assoc,b,one_mul,one_mul,
    staticRate,staticRate,← x,y]
  simp [sub_eq_add_neg,add_comm]

end ArmInput
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.ArmInput.real_pair
#print axioms LengthGrowth.TwoEnds.Motion.ArmInput.field_eq
#print axioms LengthGrowth.TwoEnds.Motion.ArmInput.rates_eq

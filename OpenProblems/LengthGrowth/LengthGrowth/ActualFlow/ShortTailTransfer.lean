import LengthGrowth.ActualFlow.ShortChain
import LengthGrowth.ActualFlow.RotatingCertificate

noncomputable section
open Real
namespace LengthGrowth.RotatingFront.Short.Packed.Shape
open Tail Matching

variable {a : Profile} {v : V2} {r : ℝ}

/-- Converting the stronger bound based at 48 to the bound based at 112
costs a factor 60000. Fifty factors of 5/4 suffice. -/
private theorem tube_transfer : tube * exp (-(64/5)) ≤ 2/10^10 := by
  have base : (60000:ℝ) ≤ exp (64/5) := by
    calc
      _ ≤ ((1/4:ℝ)+1)^50 := by norm_num
      _ ≤ (exp (1/4))^50 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 50
      _ = exp ((↑(50:ℕ):ℝ)*(1/4)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  unfold tube
  linarith only [base]

theorem transfer (h : Shape a v r) (s : ℝ) (hs : 112 ≤ s) :
    ‖readout (profileState a s)‖ ≤ (2/10^10) * exp (-(s-112)/8) := by
  have ht := h.2.2.2.1 (s-48) (by linarith)
  rw [show 48+(s-48) = s by ring] at ht
  have he : exp (-(s-48)/5) ≤ exp (-(64/5) + -(s-112)/8) :=
    Real.exp_le_exp.mpr (by linarith)
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left he tube_pos.le).trans
  rw [exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right tube_transfer (exp_pos _).le

/-- The two initial parameters stay close to the dyadic seeds. -/
theorem seed_bounds (h : Shape a v r) :
    |a.p 0 - seedP| < 1/10^13 ∧ |a.w - seedW| < 1/10^13 := by
  obtain ⟨u₀,u₁⟩ := abs_le.mp ((coord2 v 0).trans h.1)
  obtain ⟨v₀,v₁⟩ := abs_le.mp ((coord2 v 1).trans h.1)
  have hp : a.p 0 = seedP + (-33079 / 2^40)*v 0 + (-1691909 / 2^40)*v 1 :=
    congrFun h.2.1 1
  have hw : a.w = seedW + (-1473659 / 2^40)*v 0 + (-181365 / 2^40)*v 1 :=
    congrFun h.2.1 4
  unfold shot at u₀ u₁ v₀ v₁
  rw [hp,hw,abs_lt,abs_lt]
  constructor <;> constructor <;> linarith only [u₀,u₁,v₀,v₁]

/-- The 64-panel construction gives the original profile estimates
directly, without constructing an 896-panel table. -/
theorem toFront (h : Shape a v r) : Matching.Front a := by
  refine ⟨⟨congrFun h.2.1 0,congrFun h.2.1 2,congrFun h.2.1 3⟩,?_,?_,?_,h.transfer⟩
  · have b := abs_lt.mp h.seed_bounds.1
    unfold seedP at b
    constructor <;> linarith
  · have b := abs_lt.mp h.seed_bounds.2
    unfold seedW at b
    constructor <;> linarith
  · have pos (t : ℝ) (ht : 0 ≤ t) :
        a.k (-t) = -a.k t ∧ a.p (-t) = a.p t ∧ a.F (-t) = -a.F t ∧ a.G (-t) = -a.G t := by
      have e := h.2.2.1 t ht
      exact ⟨congrFun e 0, congrFun e 1, congrFun e 2, congrFun e 3⟩
    intro s
    rcases le_total 0 s with hs|hs
    · exact pos s hs
    have hn := pos (-s) (by linarith)
    rw [neg_neg] at hn
    obtain ⟨k,p,f,g⟩ := hn
    exact ⟨by linarith, p.symm, by linarith, by linarith⟩

theorem frequency_range (h : Shape a v r) : 0 < a.w ∧ a.w < 1/8 := by
  obtain ⟨lo,hi⟩ := h.toFront.freq
  constructor <;> linarith

end LengthGrowth.RotatingFront.Short.Packed.Shape
#print axioms LengthGrowth.RotatingFront.Short.Packed.Shape.toFront
#print axioms LengthGrowth.RotatingFront.Short.Packed.Shape.frequency_range

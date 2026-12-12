import LengthGrowth.ActualFlow.GapFormula

/-! Bounds on the change of the constant-coefficient differential part. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

def highSize (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  |iteratedDeriv 4 v x| + |iteratedDeriv 2 v x| + |deriv v x|

theorem high_lip {L b c : ℝ} (a : Profile) (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (hc : |c| ≤ 1/2) (v : ℝ → ℝ) (x : ℝ) :
    |highChange a L b v x - highChange a L c v x| ≤
      (512*(1+|a.w|))*(|b-c|/L)*highSize v x := by
  let n := (stretch L b)⁻¹
  let m := (stretch L c)⁻¹
  let t := |b-c|/L
  have ht : 0 ≤ t := by unfold t; positivity
  have h₄ : |n^4 - m^4| ≤ 128*t := stretch_pow_lip hL hb hc 4 (by decide)
  have h₂ : |n^2 - m^2| ≤ 128*t := stretch_pow_lip hL hb hc 2 (by decide)
  have h₁ : |n - m| ≤ 4*t := stretch_inv_diff hL hb hc
  have he : highChange a L b v x - highChange a L c v x =
      -(n^4 - m^4)*iteratedDeriv 4 v x - 5/2*(n^2-m^2)*iteratedDeriv 2 v x -
        a.w*(n-m)*deriv v x := by
    unfold highChange n m
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  simp only [abs_mul, abs_neg, abs_of_pos (show (0:ℝ) < 5/2 by norm_num)]
  have hw := abs_nonneg a.w
  calc
    _ ≤ 128*t*|iteratedDeriv 4 v x| + 5/2*(128*t)*|iteratedDeriv 2 v x| +
        |a.w| * (4*t)*|deriv v x| := by gcongr
    _ ≤ _ := by
      change _ ≤ (512*(1+|a.w|))*t*highSize v x
      rw [highSize, mul_add _ (_ + |iteratedDeriv 2 v x|), mul_add _ |iteratedDeriv 4 v x|]
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) <;>
        linarith only [ht, mul_nonneg hw ht]

theorem high_change {L b : ℝ} (a : Profile) (hL : 1 ≤ L) (hb : |b| ≤ 1/2)
    (v : ℝ → ℝ) (x : ℝ) :
    |highChange a L b v x| ≤ (512*(1+|a.w|))*(|b|/L)*highSize v x := by
  have hz : highChange a L 0 v x = 0 := by simp [highChange, stretch]
  simpa only [hz, sub_zero] using high_lip a hL hb (c := 0) (by norm_num) v x

#print axioms high_lip
#print axioms high_change

end LengthGrowth.RotatingFront.Rows.Join

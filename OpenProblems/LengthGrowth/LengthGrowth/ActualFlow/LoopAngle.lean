import LengthGrowth.ActualFlow.LoopExtend
import LengthGrowth.ActualFlow.LoopMirror

/-! A real periodic lift of the tangent angle. The two displacement
coordinates reduce to four times Q and zero, respectively. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Real

variable {R : ℝ} {k : ℝ → ℝ}

def reflected (R : ℝ) (k : ℝ → ℝ) :=
  reversePair (2*R) (reverseOdd R (fun x => -phase R k x))

theorem reflected_first (hR : 1 ≤ R) {x : ℝ} (hx : x ≤ R) :
    reflected R k x = -phase R k x := by
  rw [reflected,reversePair_left (by linarith : x ≤ 2*R),reverseOdd_left hx]

theorem angle_extension (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Function.Periodic g (4*R) ∧
      EqOn g (reflected R k) (Icc 0 (4*R)) ∧
      (∫ x in (0:ℝ)..4*R, cos (g x)) = 4 * position R k ∧
      (∫ x in (0:ℝ)..4*R, sin (g x)) = 0 := by
  let f := fun x => -phase R k x
  have h₂ : 1 ≤ 2*R := by linarith
  have h₄ : 0 < 4*R := by linarith
  have he : 4*R = 2*(2*R) := by ring
  have hc : ContinuousOn f (Icc 0 R) := by
    rw [← uIcc_of_le (zero_le_one.trans hR)]
    exact (phase_continuous hk).neg
  have hz : f R = 0 := by simp [f,phase]
  have hd := reverseOdd_cont hR hc hz
  have hs : ContinuousOn (reflected R k) (Icc 0 (4*R)) := by
    rw [he]
    exact reversePair_cont h₂ hd
  have h₀ : reflected R k 0 = reflected R k (4*R) := by
    rw [reflected,reversePair_left (by linarith : (0:ℝ) ≤ 2*R),
      reversePair_right (by linarith : 2*R ≤ 4*R),← he,sub_self]
  obtain ⟨g,hg,hp,ha⟩ := loop_extension h₄ hs h₀
  have calcInt (j : ℝ → ℝ) (hj : Continuous j) :
      (∫ x in (0:ℝ)..4*R, j (g x)) = 2 *
        ((∫ x in (0:ℝ)..R, j (f x)) + (∫ x in (0:ℝ)..R, j (-f x))) := by
    have eq : (∫ x in (0:ℝ)..4*R, j (g x)) =
        ∫ x in (0:ℝ)..4*R, j (reflected R k x) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h₄.le]
      exact fun _ hx => congrArg j (ha hx)
    rw [eq,he,reflected,pair_integral h₂ hd j hj,odd_integral hR hc hz j hj]
  refine ⟨g,hg,hp,ha,?_,?_⟩
  · rw [calcInt _ continuous_cos]
    simp only [f,cos_neg,position]
    ring
  · rw [calcInt _ continuous_sin]
    simp only [sin_neg,intervalIntegral.integral_neg,add_neg_cancel,mul_zero]


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.angle_extension

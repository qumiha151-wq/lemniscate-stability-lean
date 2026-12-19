import LengthGrowth.Smoothing.Forms

/-! # Uniform bounds by induction on polynomial expressions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


theorem Form.estimate {d w r : ℕ} {f : Scalar} (h : Form d w r f) {B : ℝ} (bp : 1≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ {g : PeriodicRegularPosition} {m : ℕ} {H x : ℝ},
      Scale g m B H → r<m → x∈Icc (0:ℝ) 1 → |pull g d (f g) x| ≤ C*H^w := by
  induction h with
  | base i =>
    exact ⟨2*B,by linarith only [bp],fun s r x => s.point i r x⟩
  | relax _ u v ih =>
    obtain ⟨C,c,b⟩ := ih
    exact ⟨C,c,fun s r x => (b s (v.trans_lt r) x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.h u) c)⟩
  | @times d w r f _ a ih =>
    obtain ⟨C,c,b⟩ := ih
    refine ⟨|a| * C,by positivity,?_⟩
    intro g m H x s rm hx
    have j : pull g d ((a • f) g) x=a*pull g d (f g) x := by
      simp only [pull,Pi.smul_apply,smul_eq_mul];ring
    rw [j,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b s rm hx) (abs_nonneg _)
  | @plus d w r f q _ _ ih jh =>
    obtain ⟨C,c,b⟩ := ih
    obtain ⟨E,e,a⟩ := jh
    refine ⟨C+E,by positivity,?_⟩
    intro g m H x s rm hx
    have j : pull g d ((f+q) g) x=pull g d (f g) x+pull g d (q g) x := by
      simp only [pull,Pi.add_apply,mul_add]
    rw [j,add_mul]
    exact (abs_add_le ..).trans (add_le_add (b s rm hx) (a s rm hx))
  | @minus d w r f q _ _ ih jh =>
    obtain ⟨C,c,b⟩ := ih
    obtain ⟨E,e,a⟩ := jh
    refine ⟨C+E,by positivity,?_⟩
    intro g m H x s rm hx
    have j : pull g d ((f-q) g) x=pull g d (f g) x-pull g d (q g) x := by
      simp only [pull,Pi.sub_apply,mul_sub]
    rw [j,add_mul]
    exact (abs_sub ..).trans (add_le_add (b s rm hx) (a s rm hx))
  | @prod d w r n v f q _ _ ih jh =>
    obtain ⟨C,c,b⟩ := ih
    obtain ⟨E,e,a⟩ := jh
    refine ⟨C*E,by positivity,?_⟩
    intro g m H x s rm hx
    have j : pull g (d+n) ((f*q) g) x=pull g d (f g) x*pull g n (q g) x := by
      simp only [pull,Pi.mul_apply,pow_add];ring
    rw [j,abs_mul,pow_add,mul_mul_mul_comm C E]
    have hh := s.hp
    exact mul_le_mul (b s rm hx) (a s rm hx) (abs_nonneg _) (by positivity)

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.Form.estimate

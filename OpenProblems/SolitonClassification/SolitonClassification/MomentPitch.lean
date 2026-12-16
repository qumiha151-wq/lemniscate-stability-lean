import SolitonClassification.MomentSwing
import SolitonClassification.MomentProbeRate

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def allowance {A : Type*} [CommRing A] (M : A) :=
  576*amplitude M^3 + 2*amplitude M*swing M + 3*amplitude M^2

namespace Marked

variable (m : Marked)

def jerk (s : ℝ) := m.curve.k s*m.along s - m.rot - 3/2*m.curve.k s^2*m.curve.v s

theorem jerk_rate (s : ℝ) :
    HasDerivAt (fun r => -m.across r - m.curve.k r^3/2) (m.jerk s) s := by
  apply ((m.across_rate s).neg.sub (((m.curve.dk s).pow 3).div_const 2)).congr_deriv
  unfold jerk
  ring

variable {m : Marked} {M : ℝ}

theorem pitch_test (h : m.Anchored) (hl : m.curve.period≤M) (s t : ℝ) :
    |m.curve.k t*m.along s - m.rot| ≤ |m.along s|/4 + allowance M := by
  obtain ⟨a,b⟩ := stress_bound h hl
  have d := zero_lt_one.trans_le a
  have p := m.curve.period_pos.trans_le hl
  have z : 0≤swing M := by unfold swing; positivity
  obtain ⟨u,hu,q⟩ := low_second (fun r => (b r).1) d m.v_rate m.jerk_rate t
  have k : |m.curve.k t - m.curve.k u| ≤ 1/4 := by
    rw [abs_sub_comm]
    refine (diff_control m.curve.dk (fun r => (b r).1) t u).trans ?_
    rw [mul_comm]
    exact hu
  have A := abs_le.mp (show |(m.curve.k t-m.curve.k u)*m.along s| ≤ 1/4*|m.along s| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right k (abs_nonneg _))
  have B := abs_le.mp (show |m.curve.k u*(m.along s-m.along u)| ≤
      2*amplitude M * swing M by
    rw [abs_mul]
    exact mul_le_mul (b u).2.2 (along_swing h hl s u) (abs_nonneg _) (by positivity))
  have C := abs_le.mp (show |m.curve.k u^2*m.curve.v u| ≤ 2*amplitude M * amplitude M by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (b u).2.1 (b u).1 (abs_nonneg _) (by positivity))
  rw [jerk,abs_le] at q
  rw [abs_le,allowance]
  constructor <;> linarith only [A.1,A.2,B.1,B.2,C.1,C.2,q.1,q.2]

theorem angular_bound (h : m.Anchored) (c : m.Reduced) (hl : m.curve.period≤M) (s : ℝ) :
    |m.along s| ≤ 4*allowance M ∧ |m.rot| ≤ 2*allowance M := by
  have p := m.curve.period_pos.trans_le hl
  have a := zero_lt_one.trans_le (stress_bound h hl).1
  have r : 0 ≤ swing M := by unfold swing; positivity
  have cp : 0≤allowance M := by unfold allowance; positivity
  by_cases f : m.FlatBend
  · have g := m.flat_drift f s
    rw [h.scale,one_mul,c f,zero_mul,add_zero] at g
    rw [g,c f,abs_zero]
    exact ⟨by positivity,by positivity⟩
  obtain ⟨x,hx⟩ := bend_zero f
  obtain ⟨y,hy⟩ := bend_lower h
  have b := pitch_test h hl s x
  rw [hx,zero_mul,zero_sub,abs_neg] at b
  have g := abs_add_le (m.curve.k y*m.along s-m.rot) m.rot
  rw [sub_add_cancel,abs_mul] at g
  have z := mul_le_mul_of_nonneg_right hy (abs_nonneg (m.along s))
  have d := pitch_test h hl s y
  constructor <;> linarith only [z,g,d,b]

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.jerk_rate
#print axioms ClosedSimilarity.ShapeMoments.Marked.pitch_test
#print axioms ClosedSimilarity.ShapeMoments.Marked.angular_bound

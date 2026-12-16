import SolitonClassification.MomentVirial

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked
variable (m : Marked)

structure Peak (D : ℝ) : Prop where
  one : 1≤D
  v : ∀ t, |m.curve.v t|≤D
  k : ∀ t, m.curve.k t^2≤2*D
  max : ∃ s, D^2 = 1 + m.loadSq s

theorem peak_exists : ∃ D : ℝ, m.Peak D := by
  have c : Continuous m.loadSq :=
    continuous_iff_continuousAt.mpr fun t => (m.load_rate t).continuousAt
  obtain ⟨s,h⟩ := cycle_top m.curve.period_pos m.load_period c
  let D := √(1+m.loadSq s)
  have hz : 0≤m.loadSq s := by unfold loadSq; positivity
  have d : 0≤D := Real.sqrt_nonneg _
  have q : D^2=1+m.loadSq s := Real.sq_sqrt (by linarith)
  refine ⟨D,by nlinarith,fun t => ?_,fun t => ?_,s,q⟩
  · have a := h t
    unfold loadSq at a q
    nlinarith only [a,q,d,sq_abs (m.curve.v t),abs_nonneg (m.curve.v t),
      pow_nonneg (sq_nonneg (m.curve.k t)) 2]
  · have a := h t
    unfold loadSq at a q
    nlinarith only [a,q,d,sq_nonneg (m.curve.v t),sq_nonneg (m.curve.k t)]

variable {m : Marked} {D M : ℝ}

theorem Peak.rate (e : m.Peak D) (t : ℝ) :
    |-2*m.curve.v t*m.across t| ≤ D*(1+m.across t^2) := by
  have d : 0≤D := zero_le_one.trans e.one
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*D*|m.across t| := by gcongr; exact e.v t
    _ = D*(2*|m.across t|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (|m.across t|-1),sq_abs (m.across t)]) d

theorem Peak.spread (e : m.Peak D) (h : m.Anchored)
    (hl : m.curve.period≤M) (s t : ℝ) :
    m.loadSq s - m.loadSq t ≤ D*(1+16*M^2)*M := by
  have d : 0≤D := zero_le_one.trans e.one
  have g := m.curve.period_pos
  have p : Function.Periodic (fun r => D*m.budget r+m.loadSq r) m.curve.period :=
    fun r => by simp only [m.budget_period r,m.load_period r]
  have q : Function.Periodic (fun r => D*m.budget r-m.loadSq r) m.curve.period :=
    fun r => by simp only [m.budget_period r,m.load_period r]
  have z (r) := mul_le_mul_of_nonneg_left (budget_lower h hl r) d
  have K : 0≤D*(1+16*M^2) := by positivity
  have a := cycle_drop g p
    (fun r => ((budget_rate h r).const_mul D).add (m.load_rate r)) K
    (fun r => by linarith only [z r,mul_nonneg d (sq_nonneg (m.curve.k r)),
      (abs_le.mp (e.rate r)).1]) s t
  have b := cycle_drop g q
    (fun r => ((budget_rate h r).const_mul D).sub (m.load_rate r)) K
    (fun r => by linarith only [z r,mul_nonneg d (sq_nonneg (m.curve.k r)),
      (abs_le.mp (e.rate r)).2]) t s
  linarith only [a,b,mul_le_mul_of_nonneg_left hl K]

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.peak_exists
#print axioms ClosedSimilarity.ShapeMoments.Marked.Peak.spread

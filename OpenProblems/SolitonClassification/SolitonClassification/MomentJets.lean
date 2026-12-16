import SolitonClassification.MomentScaleBound

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked
variable (m : Marked)

/-- Physical derivatives at unit speed. -/
def first (s : ℝ) : Slot → ℝ
  | .x => m.curve.tx s
  | .y => m.curve.ty s
  | .tx => -m.curve.k s*m.curve.ty s
  | .ty => m.curve.k s*m.curve.tx s
  | .k => m.curve.v s
  | .v => -m.across s-m.curve.k s^3/2

def accel (s : ℝ) : Slot → ℝ
  | .x => m.first s .tx
  | .y => m.first s .ty
  | .tx => -m.curve.v s*m.curve.ty s-m.curve.k s*(m.first s .ty)
  | .ty => m.curve.v s*m.curve.tx s+m.curve.k s*(m.first s .tx)
  | .k => m.first s .v
  | .v => m.jerk s

theorem first_derivative (i : Slot) (s : ℝ) :
    HasDerivAt (fun r => m.physical r i) (m.first s i) s := by
  cases i
  · exact m.curve.dx s
  · exact m.curve.dy s
  · exact m.curve.dtx s
  · exact m.curve.dty s
  · exact m.curve.dk s
  · exact m.v_rate s

theorem second_derivative (i : Slot) (s : ℝ) :
    HasDerivAt (fun r => m.first r i) (m.accel s i) s := by
  cases i
  · exact m.curve.dtx s
  · exact m.curve.dty s
  · apply ((m.curve.dk s).neg.mul (m.curve.dty s)).congr_deriv
    simp only [accel,first,Pi.neg_apply]; ring
  · apply ((m.curve.dk s).mul (m.curve.dtx s)).congr_deriv
    simp only [accel,first]
  · exact m.v_rate s
  · exact m.jerk_rate s

variable {m : Marked} {T : ℝ}

theorem Small.tangent (h : m.Small T) (s : ℝ) :
    |m.first s .tx|≤T ∧ |m.first s .ty|≤T := by
  have p := zero_le_one.trans h.one
  obtain ⟨a,b⟩ := m.unit_bounds s
  simp only [first,abs_mul,abs_neg]
  exact ⟨by simpa using mul_le_mul (h.k s) b (abs_nonneg _) p,
    by simpa using mul_le_mul (h.k s) a (abs_nonneg _) p⟩

theorem Small.first_bound (h : m.Small T) (s : ℝ) (i : Slot) :
    |m.first s i|≤jetCap T := by
  obtain ⟨t,_,a,_⟩ := jet_big h.one
  cases i
  · exact ((m.unit_bounds s).1.trans h.one).trans t
  · exact ((m.unit_bounds s).2.trans h.one).trans t
  · exact (h.tangent s).1.trans t
  · exact (h.tangent s).2.trans t
  · exact (h.v s).trans t
  · apply (abs_sub _ _).trans
    rw [abs_neg]
    exact (add_le_add (h.across s) (h.cubic s)).trans a

theorem Small.jerk (h : m.Small T) (s : ℝ) : |m.jerk s| ≤ jetCap T := by
  have a := zero_le_one.trans h.one
  have b := h.across_rate_bound s
  rw [abs_sub_comm] at b
  unfold Marked.jerk
  apply (abs_sub _ _).trans
  refine (add_le_add b ?_).trans (jet_big h.one).2.2.2
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (show (0:ℝ)<3/2 by norm_num)]
  rw [show (2:ℝ)*T^3 = 2*T^2*T by ring]
  gcongr
  · norm_num
  · exact h.k s
  · exact h.v s

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.first_derivative
#print axioms ClosedSimilarity.ShapeMoments.Marked.second_derivative
#print axioms ClosedSimilarity.ShapeMoments.Marked.Small.jerk

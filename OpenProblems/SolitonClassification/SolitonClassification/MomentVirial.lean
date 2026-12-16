import SolitonClassification.MomentCycle

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked
variable (m : Marked)

def contraction (s : ℝ) := m.curve.k s^2/2*m.curve.tangentSupport s+
  m.curve.v s*m.curve.normalSupport s

def work (s : ℝ) := m.curve.k s^2/2*m.along s + m.curve.v s*m.across s-m.rot*m.curve.k s

def budget (s : ℝ) := 4*m.contraction s-2*m.work s
def debit (s : ℝ) := m.curve.k s^2+2*m.across s^2-4*m.across s*m.curve.normalSupport s

def loadSq (s : ℝ) := m.curve.v s^2+m.curve.k s^4/4

theorem v_rate (s : ℝ) :
    HasDerivAt m.curve.v (-m.across s - m.curve.k s^3/2) s := by
  have e := m.flux s
  rw [ClosedUnitFrenetCurve.force] at e
  exact (m.curve.dv s).congr_deriv (by linarith)

theorem contract_rate (s : ℝ) :
    HasDerivAt m.contraction (m.curve.k s^2/2-m.across s*m.curve.normalSupport s) s := by
  apply (((((m.curve.dk s).pow 2).div_const 2).mul (m.curve.tangentSupport_hasDerivAt s)).add
    ((m.v_rate s).mul (m.curve.normalSupport_hasDerivAt s))).congr_deriv
  simp only [Pi.pow_apply]
  ring

theorem load_rate (s : ℝ) :
    HasDerivAt m.loadSq (-2*m.curve.v s*m.across s) s := by
  apply (((m.v_rate s).pow 2).add (((m.curve.dk s).pow 4).div_const 4)).congr_deriv
  ring

theorem budget_period : Function.Periodic m.budget m.curve.period := by
  intro t
  simp only [budget,contraction,work,m.curve.periodic_k t,m.curve.periodic_v t,
    m.curve.periodic_tangentSupport t,m.curve.periodic_normalSupport t,m.along_period t,
    m.across_period t]

theorem load_period : Function.Periodic m.loadSq m.curve.period := by
  intro t
  simp only [loadSq,m.curve.periodic_k t,m.curve.periodic_v t]

variable {m : Marked}

theorem work_rate (h : m.Anchored) (s : ℝ) :
    HasDerivAt m.work (m.curve.k s^2/2-m.across s^2) s := by
  apply ((((((m.curve.dk s).pow 2).div_const 2).mul (m.along_rate s)).add
    ((m.v_rate s).mul (m.across_rate s))).sub ((m.curve.dk s).const_mul m.rot)).congr_deriv
  simp only [Pi.pow_apply,h.scale]
  ring

theorem budget_rate (h : m.Anchored) (s : ℝ) :
    HasDerivAt m.budget (m.debit s) s := by
  apply (((m.contract_rate s).const_mul 4).sub ((work_rate h s).const_mul 2)).congr_deriv
  unfold debit
  ring

theorem support_bound (h : m.Anchored) (s : ℝ) :
    |m.curve.normalSupport s| ≤ 2*m.curve.period := by
  obtain ⟨x,y⟩ := position_bound h s
  obtain ⟨a,b⟩ := m.unit_bounds s
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_mul,two_mul]
  exact add_le_add (by simpa using mul_le_mul x b (abs_nonneg _) m.curve.period_pos.le)
    (by simpa using mul_le_mul y a (abs_nonneg _) m.curve.period_pos.le)

theorem budget_lower (h : m.Anchored) {M : ℝ} (hl : m.curve.period≤M) (s : ℝ) :
    m.curve.k s^2 + m.across s^2 ≤ m.debit s+16*M^2 := by
  have a := (support_bound h s).trans (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤2))
  have z := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at z
  unfold debit
  nlinarith only [z,sq_nonneg (m.across s - 2*m.curve.normalSupport s)]

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.v_rate
#print axioms ClosedSimilarity.ShapeMoments.Marked.budget_rate
#print axioms ClosedSimilarity.ShapeMoments.Marked.load_rate
#print axioms ClosedSimilarity.ShapeMoments.Marked.budget_lower

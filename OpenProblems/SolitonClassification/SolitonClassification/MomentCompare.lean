import SolitonClassification.MomentTest

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def vecX (q : ℚ) := coeff .dil * entry q .x - coeff .rot * entry q .y + coeff .dx
def vecY (q : ℚ) := coeff .dil * entry q .y + coeff .rot * entry q .x + coeff .dy
def uRow (q : ℚ) := vecX q * entry q .tx + vecY q * entry q .ty
def wRow (q : ℚ) := -vecX q * entry q .ty + vecY q * entry q .tx
def lead (q : ℚ) := entry 0 .k - entry q .k
def second (q : ℚ) := uRow 0 - uRow q
def third (q : ℚ) := wRow 0 - wRow q

def margin (n : ℕ) : Row := C (1/((n:ℚ)+1))
def prefer (n j : ℕ) (F G : ℚ → Row) (q : ℚ) :=
  C (j:ℚ)*F q + G q + margin n
def tie₁ (q : ℚ) := lead q ^ 2
def tie₂ (q : ℚ) := lead q ^ 2 + second q ^ 2

namespace Marked
variable (m : Marked)
def kDiff (t : ℝ) := m.curve.k 0 - m.curve.k t
def uDiff (t : ℝ) := m.along 0 - m.along t
def wDiff (t : ℝ) := m.across 0 - m.across t
def zero₁ (t : ℝ) := m.kDiff t ^ 2
def zero₂ (t : ℝ) := m.kDiff t ^ 2 + m.uDiff t ^ 2

@[simp] theorem lead_value (q : ℚ) :
    value m.coordinates (lead q) = m.kDiff (q*m.curve.period) := by
  simp [lead,kDiff,coordinates,atTime,samples,travel,physical]
@[simp] theorem second_value (q : ℚ) :
    value m.coordinates (second q) = m.uDiff (q*m.curve.period) := by
  simp [second,uRow,vecX,vecY,uDiff,along,ax,ay,coordinates,atTime,parameters,
    samples,travel,physical,data]
@[simp] theorem third_value (q : ℚ) :
    value m.coordinates (third q) = m.wDiff (q*m.curve.period) := by
  simp [third,wRow,vecX,vecY,wDiff,across,ax,ay,coordinates,atTime,parameters,
    samples,travel,physical,data]
@[simp] theorem tie₁_value (q : ℚ) :
    value m.coordinates (tie₁ q) = m.zero₁ (q*m.curve.period) := by
  simp [tie₁,zero₁]
@[simp] theorem tie₂_value (q : ℚ) :
    value m.coordinates (tie₂ q) = m.zero₂ (q*m.curve.period) := by
  simp [tie₂,zero₂]

theorem top_iff : m.TopAt 0 ↔
    (∀ t, 0≤m.kDiff t) ∧
    (∀ t, m.zero₁ t=0 → 0≤m.uDiff t) ∧
    (∀ t, m.zero₂ t=0 → 0≤m.wDiff t) := by
  simp only [kDiff,zero₁,zero₂,uDiff,wDiff,sub_nonneg,sq_eq_zero_iff,sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun t => (h t).1,fun t e => ((h t).2 e.symm).1,fun t e => ?_⟩
    have a := (sq_eq_zero_iff.mp (show (m.curve.k 0 - m.curve.k t)^2=0 by
      nlinarith [sq_nonneg (m.along 0 - m.along t)]))
    have b := (sq_eq_zero_iff.mp (show (m.along 0 - m.along t)^2=0 by
      nlinarith [sq_nonneg (m.curve.k 0 - m.curve.k t)]))
    exact ((h t).2 (sub_eq_zero.mp a).symm).2 (sub_eq_zero.mp b).symm
  · rintro ⟨k,u,w⟩ t
    refine ⟨k t,fun e => ⟨u t e.symm,fun h => w t ?_⟩⟩
    rw [e,h]
    ring

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.top_iff
#print axioms ClosedSimilarity.ShapeMoments.Marked.second_value
#print axioms ClosedSimilarity.ShapeMoments.Marked.third_value

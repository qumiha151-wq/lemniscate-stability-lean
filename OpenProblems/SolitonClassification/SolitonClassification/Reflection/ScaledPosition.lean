import SolitonClassification.Reflection.EllipseSymmetry

/-! # The exact profile in the construction scale -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

namespace Oval

def pos (p : Journey) (s : ℝ) := p.point s/(p.R:ℂ)

variable (p : Journey)

theorem coords (s : ℝ) :
    pos p s=(√(p.arc.w s):ℂ)*((p.arc.x s:ℂ)+(p.arc.y s:ℂ)*Complex.I)*spin (p.arc.ψ s) := by
  have v : (p.R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr p.Rp.ne'
  rw [pos,Journey.point,Journey.amp,Journey.offset,Journey.basis,Complex.ofReal_mul]
  field_simp

theorem restrict {s : ℝ} (h : s∈Icc (0:ℝ) 1) : pos p s=observe (p.z s) := by
  rw [coords,Journey.arc,(Hits.w_match _ _).agrees h,p.hits.x_match.agrees h,
    (Hits.y_match _ _).agrees h,p.hits.ψ_match.agrees h]
  rfl

theorem flipped {s : ℝ} (h : s∈Icc (0:ℝ) 1) : pos p (-s)= -conj (pos p s) := by
  rw [coords,restrict p h,Journey.arc,(Hits.w_match _ _).parity s h,
    p.hits.x_match.parity s h,(Hits.y_match _ _).parity s h,p.hits.ψ_match.parity s h]
  simp only [one_mul,neg_one_mul,asArc,observe,spin_eq,sin_neg,cos_neg,
    map_mul,map_add,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

theorem advanced (s : ℝ) : pos p (s+2)=spin p.turn*pos p s := by
  simp only [pos,Journey.point,p.amp_p _,p.offset_p _,Journey.basis,p.ψ_step,spin_add]
  ring

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.restrict
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.flipped
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.advanced

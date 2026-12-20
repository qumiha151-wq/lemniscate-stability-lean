import SolitonClassification.Reflection.TrueScale

/-! # The rescaled curve on a support lap and its Euclidean symmetries -/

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

def drawing (q : Profile) (x : ℝ) := q.X x/(q.A:ℂ)
def scene (p : Journey) (q : Profile) (s : ℝ) := drawing q (p.clock s)

variable {p : Journey} {q : Profile} (e : q.X=p.curve)
include e

theorem scene_eq (s : ℝ) :
    scene p q s=((p.R/q.A:ℝ):ℂ)*pos p s := by
  have k : (p.R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr p.Rp.ne'
  have v : (q.A:ℂ)≠0 := Complex.ofReal_ne_zero.mpr q.Ap.ne'
  rw [scene,drawing,e,Journey.curve,Function.comp_apply,Journey.parameter,
    p.clock.symm_apply_apply,pos,Complex.ofReal_div]
  field_simp

theorem scene_step (s : ℝ) : scene p q (s+2)=spin p.turn*scene p q s := by
  rw [scene_eq e,scene_eq e,advanced];ring

theorem scene_flip {s : ℝ} (b : s∈Icc (0:ℝ) 1) :
    scene p q (-s)= -conj (scene p q s) := by
  rw [scene_eq e,scene_eq e,flipped _ b,map_mul,Complex.conj_ofReal];ring

omit e in
theorem drawing_range (p : Journey) (q : Profile) : range (drawing q)=range (scene p q) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨p.clock.symm x,by rw [scene,p.clock.apply_symm_apply]⟩
  rintro ⟨s,rfl⟩
  exact ⟨p.clock s,rfl⟩

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.scene_eq
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.scene_step

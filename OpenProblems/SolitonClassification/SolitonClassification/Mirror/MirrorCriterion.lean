import SolitonClassification.Mirror.ReflectionSupports

/-! # Recovering the reflection through the unique similarity center from even curvature -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

theorem reflect_image {p : Profile} {s : ℝ} (e : EvenAt p.c.k s) (x : ℝ) :
    p.X (s-x)= -(p.T s^2)*conj (p.X (s+x)) := by
  rw [p.reconstruct,p.reconstruct (s+x),(support_swap e x).1,(support_swap e x).2.1,
    reversed_frame e x,map_mul,map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.conj_ofReal,Complex.ofReal_neg]
  ring

theorem mirror_iff_even (p : Profile) (s : ℝ) :
    MirrorPoint p.X s ↔ EvenAt p.c.k s := by
  refine ⟨fun y => y.even,fun e => ⟨-(p.T s^2),?_,reflect_image e⟩⟩
  rw [norm_neg,norm_pow,unit_tangent,one_pow]

theorem mirror_data {p : Profile} {s : ℝ} (m : MirrorPoint p.X s) :
    p.b=0 ∧ p.a=1 ∧ NormalMark p s :=
  ⟨(pure_at m.even).1,(pure_at m.even).2,normal_mark m.even⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.mirror_iff_even
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.mirror_data

import SolitonClassification.Cycles.ChartCoefficients

/-! # Exact reduced ODE in fast-phase time including both generator terms -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Cycles
open Reflection SlowStress Mirror

variable {p : Profile} (g : p.slow.Chart)

theorem body_d (x : ℝ) :
    HasDerivAt (bodyAt g)
      (sample (gain g x) (p.a-1) p.b (bodyAt g x).1.1 (bodyAt g x).1.2
        (bodyAt g x).2 (p.slow.rate*x)) x := by
  have d := projected g x
  have a := d.dx.comp x (g.time_d x)
  have b := d.dy.comp x (g.time_d x)
  have c := d.dw.comp x (g.time_d x)
  rw [Arc.sample,Profile.view_θ,mul_right_comm,←gain] at a b
  rw [Arc.sample,Profile.view_θ,Profile.view_w,mul_right_comm,←gain] at c
  have e : (Profile.viewArc g).w=p.slow.w := funext (Profile.view_w g)
  rw [e] at c
  exact (a.prodMk b).prodMk c

omit g in
theorem scaled_sample (H r a b x y w t : ℝ) :
    H • sample (1/r) a b x y w t=sample (H/r) a b x y w t := by
  unfold sample
  ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

omit g in
theorem translated_sample {d : ℝ} (u : p.SectionAt d)
    (H a b x y w t : ℝ) :
    sample H a b x y w (p.slow.rate*(t+d))=sample H a b x y w (p.slow.rate*t) := by
  unfold Profile.SectionAt at u
  simp only [sample,u]

end Cycles

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.body_d
#print axioms ClosedSimilarity.Limits.Selected.Family.Cycles.translated_sample

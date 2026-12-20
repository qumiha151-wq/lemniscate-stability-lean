import SolitonClassification.Reflection.QuarterWindow

/-! # Uniform support-lap approximation and the loss per extra lap -/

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

open Axes
variable {a : ℝ} {P : ℕ → Journey} {M N : ℕ → ℕ} {X : ℕ → Profile} (s : Laps a P M N X)
include s

theorem one_lap : TendstoUniformlyOn (fun j => scene (P j) (X j)) (trace a)
    atTop (Icc (-1:ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε i
  filter_upwards [relation s,Metric.tendstoUniformlyOn_iff.mp (quadrant s) ε i]
    with j e h t b
  rcases le_total 0 t with l|l
  · exact h t ⟨l,b.2⟩
  have k : -t∈Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr l,by linarith [b.1]⟩
  have w := h (-t) k
  have z := scene_flip e k
  have y := trace_neg s.ratio.1 (-t)
  rw [neg_neg] at z y
  rw [z,y]
  simpa only [dist_neg_neg,Complex.dist_conj_conj] using w

omit s in
theorem change {a : ℝ} (i : a∈Ioo (0:ℝ) 1) {p : Journey} {q : Profile} (e : q.X=p.curve)
    (t : ℝ) : |dist (trace a (t+2)) (scene p q (t+2))-dist (trace a t) (scene p q t)|≤
      ‖spin p.turn+1‖*D := by
  have d : dist (trace a t) (scene p q t)=dist (spin p.turn*trace a t) (spin p.turn*scene p q t) :=
    by rw [dist_eq_norm,dist_eq_norm,←mul_sub,norm_mul,spin_unit,one_mul]
  rw [trace_step i.1,scene_step e,d]
  apply (abs_dist_sub_le _ _ _).trans
  rw [dist_comm,dist_eq_norm,sub_neg_eq_add,show spin p.turn*trace a t+trace a t=(spin p.turn+1)*trace a t by ring,norm_mul]
  exact
    mul_le_mul_of_nonneg_left (radial i (anomaly a (quarterMass a*t))).2 (norm_nonneg (spin p.turn+1))

end Oval

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.one_lap
#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Oval.change

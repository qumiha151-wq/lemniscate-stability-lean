import SolitonClassification.Mirror.SupportRecovery

/-! # A geometric self-similarity has unit rate and follows the sign of its action on the plane -/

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

open Phased

theorem cumulative_step (p : Profile) (x : ℝ) :
    cumulative p.c.k (x+p.c.period)=cumulative p.c.k x+p.rotation := by
  have v := p.c.periodic_k.intervalIntegral_add_eq x 0
  rw [zero_add,←cumulative_sub p.curvature_cont] at v
  exact sub_eq_iff_eq_add'.mp v

theorem oriented_step (p : Profile) (x : ℝ) {r : ℝ} (h : |r|=1) :
    cumulative p.c.k (x+r*p.c.period)-cumulative p.c.k x=r*p.rotation := by
  rcases eq_or_eq_neg_of_abs_eq h with i|i
  · rw [i,one_mul,one_mul,cumulative_step,add_sub_cancel_left]
  have v := cumulative_step p (x-p.c.period)
  rw [sub_add_cancel] at v
  rw [i,neg_one_mul,neg_one_mul,←sub_eq_add_neg]
  linarith

namespace Change
variable {p : Profile} {δ s r : ℝ} (h : Change p p δ s r)
include h

theorem orientation (v : p.rotation≠0) : r=δ := by
  let f x := cumulative p.c.k x-δ*cumulative p.c.k (s+r*x)
  have e (x : ℝ) : HasDerivAt f 0 x := by
    apply ((cumulative_d p.curvature_cont x).sub
      (((cumulative_d p.curvature_cont _).comp x
        (ShapeMoments.Shooting.label_rate s r x)).const_mul δ)).congr_deriv
    rw [h.law x,ShapeMoments.Shooting.label];ring
  have k := is_const_of_deriv_eq_zero (fun x => (e x).differentiableAt)
    (fun x => (e x).deriv) p.c.period 0
  have u : cumulative p.c.k 0=0 := by simp [cumulative]
  have i : cumulative p.c.k p.c.period=p.rotation := rfl
  simp only [f,mul_zero,add_zero,u,i] at k
  have y := oriented_step p s (h.same_scale rfl)
  apply mul_right_cancel₀ v
  rcases h.sign with rfl|rfl <;> linarith

end Change

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.Change.orientation

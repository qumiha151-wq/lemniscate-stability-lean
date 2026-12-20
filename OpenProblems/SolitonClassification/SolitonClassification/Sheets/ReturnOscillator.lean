import SolitonClassification.Sheets.CellOrigin

/-! # Coincident velocity states differ by an integral period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror

theorem same_state {x y : ℝ} (h : M y=M x) (v : V y=V x) : V (y-x)=1 := by
  let f (a t : ℝ) := (M (t+a),V (t+a))
  have d (a t : ℝ) : HasDerivAt (f a) (Limits.field (1,f a t)) t := by
    have i := (hasDerivAt_id' t).add_const a
    apply (((M_d _).comp t i).prodMk ((V_d _).comp t i)).congr_deriv
    simp [f,Limits.field]
  have e : f y (-x)=f x (-x) := by
    refine clock_unique (a:=-|x|-1) (b:=|x|+1) (x:=0) (r:=fun _ => 1)
      ⟨by linarith [abs_nonneg x],by linarith [abs_nonneg x]⟩ continuousOn_const
      (fun t _ => d y t) (fun t _ => d x t) (by simp [f,h,v])
      ⟨by linarith [le_abs_self x],by linarith [neg_abs_le x]⟩
  simpa only [f,neg_add_cancel,neg_add_eq_sub,V_at_start] using (Prod.mk.inj e).2

theorem full_period {t : ℝ} (h : V t=1) : ∃ j : ℤ, t=j*cycle := by
  rcases lt_trichotomy 0 t with i|i|i
  · obtain ⟨j,_,e⟩ := V_return h i
    exact ⟨j,by exact_mod_cast e⟩
  · exact ⟨0,by simp [←i]⟩
  · obtain ⟨j,_,e⟩ := V_return ((origin_symmetry t).2.trans h) (neg_pos.mpr i)
    exact ⟨-(j:ℤ),by push_cast;linarith⟩

theorem phase_options {a b : ℝ} (h : M b=M a) :
    (∃ j : ℤ, b=a+j*cycle) ∨ (∃ j : ℤ, b= -a-span+j*cycle) := by
  have d : V b^2=V a^2 := by have e := oval b;rw [h] at e;linarith [oval a]
  have r := half_motion (-a-span)
  rw [←show span=cycle/2 from rfl,sub_add_cancel,(origin_symmetry a).1,
    (origin_symmetry a).2] at r
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp d with e|e
  · obtain ⟨j,w⟩ := full_period (same_state h e)
    exact .inl ⟨j,by linarith⟩
  · obtain ⟨j,w⟩ := full_period (same_state (x:=-a-span) (y:=b)
      (by linarith [r.1]) (by linarith [r.2]))
    exact .inr ⟨j,by linarith⟩

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.phase_options

import SolitonClassification.Reflection.OneSidedJoin

/-! # Global differentiability at all reflection seams -/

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

namespace Glue

variable {f g D : ℝ → ℝ} {a c : ℝ}

theorem Matches.step (m : Matches g f a c) (x : ℝ) : g (x+2)=g x+2*c := by
  simpa using m.shift x 1

theorem Matches.periodic (m : Matches g f a 0) : Function.Periodic g 2 := by
  intro t
  rw [m.step,mul_zero,add_zero]

theorem propagate (m : Matches g f a c) (l : Function.Periodic D 2)
    (u : ∀ x∈Icc (-1:ℝ) 1, HasDerivWithinAt g (D x) (Icc (-1) 1) x) :
    ∀ x, HasDerivAt g (D x) x := by
  have a1 (x : ℝ) (h : x∈Icc 1 3) : HasDerivWithinAt g (D x) (Icc 1 3) x := by
    have w : MapsTo (fun s : ℝ => s-2) (Icc 1 3) (Icc (-1) 1) :=
      fun t y => ⟨by linarith [y.1],by linarith [y.2]⟩
    have v := ((u (x-2) (w h)).comp x
      ((hasDerivAt_id' x).sub_const 2).hasDerivWithinAt w).add_const (2*c)
    rw [mul_one,l.sub_eq] at v
    have e (s : ℝ) : g s=g (s-2)+2*c := by rw [←m.step,sub_add_cancel]
    exact v.congr (fun s _ => e s) (e _)
  have b (x : ℝ) (h : x∈Ico 0 (0+2)) : HasDerivAt g (D x) x := by
    have i : Icc (-1:ℝ) 1 ∪ Icc 1 3=Icc (-1) 3 :=
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    have t := join (g:=g) (d:=D x) (x:=x)
      (by rw [i];exact ⟨by linarith [h.1],by linarith [h.2]⟩)
      isClosed_Icc isClosed_Icc (u x) (a1 x)
    rw [i] at t
    exact t.hasDerivAt (Icc_mem_nhds (by linarith [h.1]) (by linarith [h.2]))
  intro x
  obtain ⟨n,y,_⟩ := existsUnique_add_zsmul_mem_Ico (show (0:ℝ)<2 by norm_num) x 0
  have v := ((b _ y).comp x ((hasDerivAt_id' x).add_const (n • (2:ℝ)))).sub_const
    ((n • (2:ℝ))*c)
  rw [mul_one,l.zsmul n x] at v
  apply v.congr_of_eventuallyEq
  exact Eventually.of_forall fun z => by simp only [Function.comp_apply,m.shift,add_sub_cancel_right]

end Glue

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Glue.propagate

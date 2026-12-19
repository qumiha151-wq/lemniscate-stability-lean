import SolitonClassification.Limits.ConstantTangent

/-! # A zero-stress interval off the center is traversed radially at unit speed -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace FullTrace
variable {Y W : ℝ → ℂ} {s t : ℝ} (a : FullTrace Y W)
include a

theorem radial_segment {S : Set ℝ} (c : Convex ℝ S) (o : IsOpen S) (m : s∈S)
    (z : ∀ y ∈ S, W y=0) (j : ∀ y ∈ S, 0<‖Y y‖) :
    ∃ b : ℝ, ∃ v : ℂ, ‖v‖=1 ∧ b ∉ S ∧ ∀ t ∈ closure S,
      Y t=(↑(t-b):ℂ)*v ∧ W t=0 := by
  have u (x) (hx : x∈S) : ∀ᶠ y in 𝓝 x, W y=0 := (o.eventually_mem hx).mono z
  let v := deriv Y s
  obtain ⟨_,hv,h⟩ := a.radial (u s m) (j s m)
  have g : ∃ b : ℝ, Y s=(↑(s-b):ℂ)*v := by
    have e : (‖Y s‖:ℂ)*axis Y s=Y s :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (j s m).ne')
    unfold v
    rcases h with h|h
    · exact ⟨s-‖Y s‖,by rw [h,sub_sub_cancel,e]⟩
    exact ⟨s+‖Y s‖,by rw [h,show s-(s+‖Y s‖)= -‖Y s‖ by ring,
      Complex.ofReal_neg,neg_mul_neg,e]⟩
  obtain ⟨b,l⟩ := g
  let f (x : ℝ) := (↑(x-b):ℂ)*v
  have h (y : ℝ) (i : y∈S) : Y y=f y := by
    have k : Y y-f y=Y s-f s := by
      apply zero_derivative (f:=fun r => Y r-f r) c m i
      intro t ht
      apply ((a.radial (u t ht) (j t ht)).1.sub
        (((hasDerivAt_id' t).sub_const b).ofReal_comp.mul_const v)).congr_deriv
      rw [a.constant_tangent c o z j m ht,Complex.ofReal_one,one_mul,sub_self]
    exact sub_eq_zero.mp (k.trans (sub_eq_zero.mpr l))
  refine ⟨b,v,hv,?_,fun t ht => ⟨?_,?_⟩⟩
  · intro i
    have r := j b i
    rw [h b i] at r
    simp [f] at r
  · exact closure_minimal (show S ⊆ {t | Y t=f t} from fun _ i => h _ i)
      (isClosed_eq a.yc (by unfold f;fun_prop)) ht
  · exact closure_minimal (show S ⊆ {t | W t=0} from fun _ i => z _ i)
      (isClosed_eq a.wc continuous_const) ht

end FullTrace

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.FullTrace.radial_segment

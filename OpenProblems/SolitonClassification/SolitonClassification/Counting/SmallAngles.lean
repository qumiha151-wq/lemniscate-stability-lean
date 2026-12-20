import SolitonClassification.Counting.SubsetTwice

/-! # The crossing sine is intrinsic to the double point. -/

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

namespace Counting
open Series

variable {p : Profile} {s t u v K : ℝ}

def narrow (p : Profile) (K : ℝ) :=
  {z | ∃ s t, Collision p s t ∧ p.X s=z ∧ sineAt p s t<K⁻¹}

theorem narrow_sub (p : Profile) (K : ℝ) : narrow p K ⊆ selfPoints p := by
  rintro _ ⟨_,_,a,rfl,_⟩
  exact a.point

theorem sine_swap (p : Profile) (s t : ℝ) : sineAt p s t=sineAt p t s := by
  rw [sineAt,sineAt,wedge_eq,wedge_eq,←abs_neg]
  congr 1
  ring

theorem DoubleOnly.sine_eq (h : DoubleOnly p) (a : Collision p s t) (b : Collision p u v)
    (e : p.X s=p.X u) : sineAt p s t=sineAt p u v := by
  by_cases i : s=u
  · subst u
    rw [(h a).2 b]
  · have c : Collision p s u := ⟨a.1,b.1,i,e⟩
    rw [(h a).2 c,(h b).2 c.symm,sine_swap]

theorem DoubleOnly.small (h : DoubleOnly p) (a : Collision p s t) :
    p.X s∈narrow p K ↔ sineAt p s t<K⁻¹ := by
  refine ⟨?_,fun i => ⟨s,t,a,rfl,i⟩⟩
  rintro ⟨u,v,b,e,l⟩
  rwa [h.sine_eq a b e.symm]

theorem scaled_small {H z : ℝ} (w : 0<K) (q : K^2<twoThirds H)
    (h : band K (twoThirds H*z)) : z<K⁻¹ := by
  by_contra! e
  have y := mul_le_mul_of_nonneg_left e (show 0≤twoThirds H by
    exact le_trans (sq_nonneg K) q.le)
  have m : K < twoThirds H*K⁻¹ := by rw [←div_eq_mul_inv,lt_div_iff₀ w,←sq];exact q
  exact m.not_ge (y.trans h.2)

end Counting
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Counting.DoubleOnly.small

import SolitonClassification.Gap.BarrierSize

/-! # A maximum principle for excluding zero from a periodic scalar observable. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

theorem price_lower {h k r : ℝ} (p : 0<r) (a : |h|≤r/128) (b : |k|≤r/16) :
    -(3/128)*r^2≤r*h-4*k^2 := by
  have i := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at i
  linarith only [i,mul_le_mul_of_nonneg_left (abs_le.mp a).1 p.le]

theorem price_upper {h k r : ℝ} (p : 0<r) (a : |h|≤r/128) (b : r/8≤|k|) :
    r*h-4*k^2< -(3/128)*r^2 := by
  have i := pow_le_pow_left₀ (by positivity) b 2
  rw [sq_abs] at i
  linarith only [i,mul_le_mul_of_nonneg_left (abs_le.mp a).2 p.le,sq_pos_of_pos p]

theorem periodic_barrier {f g u v : ℝ → ℝ} {l r : ℝ} (p : 0<r) (q : 0<l)
    (a : Function.Periodic f l) (b : Function.Periodic g l)
    (d : ∀ t, HasDerivAt f (u t) t) (e : ∀ t, HasDerivAt g (v t) t)
    (w : ∀ t, |g t|≤r/128) (j : ∀ t, |f t|≤r/8 → |u t|<v t) :
    ∀ t, r/16< |f t| := by
  let P := fun x => r*g x-4*f x^2
  have s (x : ℝ) : HasDerivAt P (r*v x-8*f x*u x) x := by
    apply (((e x).const_mul r).sub (((d x).pow 2).const_mul 4)).congr_deriv
    norm_num;ring
  have l₀ : Function.Periodic P l := fun x => by simp only [P,a x,b x]
  obtain ⟨x,y⟩ := Pitch.peak (continuous_iff_continuousAt.mpr fun t =>
    (s t).continuousAt) l₀ q
  intro t
  by_contra! m
  have i : |f x|≤r/8 := by
    by_contra! h
    exact (price_upper p (w x) h.le).not_ge ((price_lower p (w t) m).trans (y t))
  have z := (show IsLocalMax P x from Eventually.of_forall y).hasDerivAt_eq_zero (s x)
  have A := mul_le_mul_of_nonneg_right i (abs_nonneg (u x))
  have B := le_abs_self (f x*u x)
  rw [abs_mul] at B
  linarith only [z,A,B,mul_lt_mul_of_pos_left (j x i) p]

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.periodic_barrier

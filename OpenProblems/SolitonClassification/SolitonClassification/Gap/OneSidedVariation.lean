import SolitonClassification.Gap.ZeroTurnStress

/-! # One-sided derivative control gives two-sided oscillation over a period. -/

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

theorem ordered_cost {f g u v : ℝ → ℝ} {A : ℝ}
    (d : ∀ t, HasDerivAt f (u t) t) (e : ∀ t, HasDerivAt g (v t) t)
    (h : ∀ t, u t≤A*v t) : Monotone (fun t => A*g t-f t) := by
  have m (t : ℝ) : HasDerivAt (fun t => A*g t-f t) (A*v t-u t) t :=
    ((e t).const_mul A).sub (d t)
  exact monotone_of_deriv_nonneg (fun t => (m t).differentiableAt)
    fun t => by rw [(m t).deriv];exact sub_nonneg.mpr (h t)

theorem periodic_cost {f g u v : ℝ → ℝ} {A l : ℝ} (i : 0<l) (j : Function.Periodic f l)
    (d : ∀ t, HasDerivAt f (u t) t) (e : ∀ t, HasDerivAt g (v t) t)
    (h : ∀ t, |u t|≤A*v t) (t : ℝ) : |f t-f 0|≤A*(g l-g 0) := by
  have m := ordered_cost d e (fun t => (le_abs_self _).trans (h t))
  have a (t) : HasDerivAt (fun x => -f x) (-u t) t := (d t).neg
  have n := ordered_cost a e (fun t => (neg_le_abs _).trans (h t))
  obtain ⟨x,v,w⟩ := j.exists_mem_Ico i t 0
  rw [zero_add] at v
  rw [w,abs_le]
  have b := j 0
  rw [zero_add] at b
  have r := m v.2.le
  have q := n v.2.le
  constructor <;> linarith only [b,r,q,m v.1,n v.1]

theorem one_sided {f g u v : ℝ → ℝ} {A l : ℝ} (i : 0<l) (j : Function.Periodic f l)
    (d : ∀ t, HasDerivAt f (u t) t) (e : ∀ t, HasDerivAt g (v t) t)
    (p : Monotone g) (r : 0≤A) (h : ∀ t, u t≤A*v t) (t : ℝ) :
    |f t-f 0|≤A*(g l-g 0) := by
  have m := ordered_cost d e h
  obtain ⟨x,v,w⟩ := j.exists_mem_Ico i t 0
  rw [zero_add] at v
  rw [w,abs_le]
  have b := j 0
  rw [zero_add] at b
  constructor <;> linarith only [b,m v.1,m v.2.le,
    mul_le_mul_of_nonneg_left (p v.1) r,mul_le_mul_of_nonneg_left (p v.2.le) r]

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.one_sided
#print axioms ClosedSimilarity.Limits.Selected.Gap.periodic_cost

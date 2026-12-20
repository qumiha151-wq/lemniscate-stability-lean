import SolitonClassification.Transverse.FromPast

/-! # All quiet trajectories lie in the same strictly ordered difference cone -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
open FrozenStress
namespace Quiet
variable {z y : Orbit} {x : ℝ}

def separation (z y : Orbit) (t : ℝ) :=
  Cone.form (z.k t-y.k t) (z.v t-y.v t) (z.f t-y.f t)

theorem difference (i : Quiet z x) (j : Quiet y x) : ∃ d,
    HasDerivAt (separation z y) d x ∧
    Cone.energy (z.k x-y.k x) (z.v x-y.v x) (z.f x-y.f x) ≤ d := by
  let u := -((z.k x^3-y.k x^3)/2)
  let v := z.k x*z.g x-y.k x*y.g x-(z.k x-y.k x)
  have b : HasDerivAt (z.v-y.v) (z.f x-y.f x+u) x := by
    apply ((z.dv x).sub (y.dv x)).congr_deriv
    unfold u Orbit.f
    ring
  have c : HasDerivAt (z.f-y.f) (z.k x-y.k x+v) x := by
    apply ((z.f_hasDerivAt x).sub (y.f_hasDerivAt x)).congr_deriv
    unfold v
    ring
  refine ⟨_,Cone.form_d rfl rfl rfl ((z.dk x).sub (y.dk x)) b c,Cone.increase ?_ ?_⟩
  · rw [show |u| = |(z.k x^3-y.k x^3)/2| from abs_neg _]
    apply (cubic i.1 j.1).trans
    unfold Cone.size
    linarith only [abs_nonneg (z.v x-y.v x),abs_nonneg (z.f x-y.f x)]
  · apply (i.normal j).trans
    unfold Cone.size
    linarith only [abs_nonneg (z.v x-y.v x)]

theorem form_lower (i : Quiet z x) (j : Quiet y x) : -15 ≤ separation z y x := by
  have k {a b : ℝ} (p : |a| ≤ 1/1000) (q : |b| ≤ 1/1000) : (a-b)^2 ≤ 1 := by
    have e : |a-b| ≤ 1 := (abs_sub _ _).trans (by linarith)
    simpa using pow_le_pow_left₀ (abs_nonneg _) e 2
  unfold separation Cone.form Cone.energy
  linarith only [k i.1 j.1,k i.2.1 j.2.1,k i.2.2.1 j.2.2.1,
    sq_nonneg (z.k x-y.k x+(z.v x-y.v x)+(z.f x-y.f x))]

theorem ordered {b : ℝ} (i : ∀ t ≤ b, Quiet z t) (j : ∀ t ≤ b, Quiet y t) (k : x ≤ b) :
    0 ≤ separation z y x := by
  apply past_nonnegative k (fun t l => (i t l).form_lower (j t l))
  intro t l
  obtain ⟨d,h,g⟩ := (i t l).difference (j t l)
  refine ⟨d,h,le_trans (by unfold Cone.energy;positivity) g,?_⟩
  unfold separation Cone.form
  linarith only [g,sq_nonneg (z.k t-y.k t+(z.v t-y.v t)+(z.f t-y.f t))]

end Quiet

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Quiet.ordered

import SolitonClassification.Transverse.PastSeparation

/-! # One scalar labels a quiet incoming state and determines the signs of its coordinates -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

open FrozenStress

def still : Orbit where
  k _ := 0
  v _ := 0
  p _ := 0
  q _ := 1
  dk _ := hasDerivAt_const _ _
  dv _ := by simpa using hasDerivAt_const (𝕜:=ℝ) _ (0:ℝ)
  dp _ := by simpa using hasDerivAt_const (𝕜:=ℝ) _ (0:ℝ)
  dq _ := by simpa using hasDerivAt_const (𝕜:=ℝ) _ (1:ℝ)
  unit _ := by norm_num

def total (z : Orbit) (s : ℝ) := z.k s+z.v s+z.f s

theorem cone_agree {a b c : ℝ} (l : 0 ≤ Cone.form a b c) (s : a+b+c=0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [Cone.form,Cone.energy,s] at l
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [l,sq_nonneg a,sq_nonneg b,sq_nonneg c]

theorem cone_order {a b c : ℝ} (l : 0 ≤ Cone.form a b c) (s : 0 < a+b+c) :
    0 < a ∧ 0 < b ∧ 0 < c := by
  have u (x y z : ℝ) (d : x+y+z=a+b+c) (e : x^2+y^2+z^2=a^2+b^2+c^2) : 0 < x := by
    by_contra! j
    have t : a+b+c ≤ y+z := by linarith only [d,j]
    unfold Cone.form Cone.energy at l
    linarith only [l,e,pow_le_pow_left₀ s.le t 2,sq_nonneg (y-z),sq_nonneg x,
      pow_pos s 2]
  exact ⟨u a b c rfl rfl,u b a c (by ring) (by ring),u c b a (by ring) (by ring)⟩

namespace Quiet
variable {z y : Orbit} {x b : ℝ}

theorem positive_form (i : ∀ t ≤ b, Quiet z t) (l : x ≤ b) :
    0 ≤ Cone.form (z.k x) (z.v x) (z.f x) := by
  have h := ordered i (y:=still) (fun _ _ => by norm_num [Quiet,still,Orbit.f,Orbit.g]) l
  simpa [separation,still,Orbit.f] using h

theorem same (i : ∀ t ≤ b, Quiet z t) (j : ∀ t ≤ b, Quiet y t)
    (l : x ≤ b) (g : total z x=total y x) :
    z.k x=y.k x ∧ z.v x=y.v x ∧ z.p x=y.p x ∧ z.q x=y.q x := by
  unfold total at g
  have h := cone_agree (ordered i j l) (by linarith only [g])
  have e := (i x l).compare (j x l)
  rw [h.2.2,abs_zero,abs_nonpos_iff] at e
  exact ⟨sub_eq_zero.mp h.1,sub_eq_zero.mp h.2.1,neg_injective (sub_eq_zero.mp h.2.2),
    sub_eq_zero.mp e⟩

end Quiet

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Quiet.same
#print axioms ClosedSimilarity.Limits.Ray.Quiet.positive_form

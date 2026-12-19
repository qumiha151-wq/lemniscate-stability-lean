import SolitonClassification.Radius.Contact

/-! # Local selection by a linearly penalized stress maximum -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Radius Pitch

/-- A large normal force at the center cannot coexist with small stress
throughout the window. Neither the load nor the stress needs to be controlled
outside the indicated interval. -/
theorem local_contact {a b M x : ℝ} {z : Orbit a b} (p : Parameters)
    (one : 1 ≤ M) (ap : 0 ≤ a) (u : a*M ≤ p.d) (w : |b| ≤ p.d)
    (cap : ∀ y, |y-x| ≤ 8*p.T*M →
      1/2 ≤ z.R y ∧ z.R y ≤ 1 ∧ size z y ≤ M) : |z.F x| < p.θ := by
  let f (s : ℝ) := min M (size z s)
  have v : 0 < 4*p.T := mul_pos (by norm_num) p.tp
  have c (s) : f s ≤ M := min_le_left _ _
  obtain ⟨t,s,j⟩ := penalized (continuous_const.min (size_cont z))
    (fun y => le_min (by linarith : 0 ≤ M) (size_nn z y)) c x v
  change |t-x| ≤ 4*p.T*f t at s
  change ∀ y, 4*p.T*f y-|y-x| ≤ 4*p.T*f t-|t-x| at j
  have m : 0 ≤ 4*p.T*M := mul_nonneg v.le (by linarith)
  have d : |t-x| ≤ 4*p.T*M := s.trans (mul_le_mul_of_nonneg_left (c t) v.le)
  have eq (y) (k : |y-x| ≤ 8*p.T*M) : f y = size z y :=
    min_eq_right (cap y k).2.2
  let h := max 1 (size z t)
  have l : 1 ≤ h := le_max_left _ _
  have k : h ≤ M := max_le one (cap t (by linarith)).2.2
  have le : f t ≤ h := (min_le_right _ _).trans (le_max_right _ _)
  have r := mul_le_mul_of_nonneg_left le v.le
  have e := mul_le_mul_of_nonneg_left k v.le
  have g : h ≤ 4*p.T*h :=
    le_mul_of_one_le_left (by linarith) (by linarith [p.long])
  have patch (q : ℝ) (dist : |q-x| ≤ |t-x|) : Patch z p h q := by
    have inside (y) (i : |y-q| ≤ 4*p.T*h) : |y-x| ≤ 8*p.T*M := by
      linarith [abs_sub_le y q x]
    refine ⟨l,ap,(mul_le_mul_of_nonneg_left k ap).trans u,w,
      fun y i => (cap y (inside y i)).2.1,?_,
      fun y i => (cap y (inside y (i.trans g))).1⟩
    intro y i
    have bnd := j y
    rw [eq y (inside y i)] at bnd
    apply le_of_mul_le_mul_left _ v
    linarith [abs_sub_le y q x]
  by_contra! large
  exact (patch x (by simp)).no_contact ((patch t le_rfl).moderate rfl) large

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.local_contact

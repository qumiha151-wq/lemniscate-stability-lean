import SolitonClassification.Limits.BoundedOrbit

/-! # Period-independent exponential decay for positive relative stress -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Exponential

/-- Both normalizations use the actual maximum stress and the same constants.
No bound on the period, winding, crossings or bending appears. -/
theorem circuit_exponential_pitch {δ : ℝ} (d : 0<δ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ p : Circuit, δ≤p.minimumStress →
      |p.b/p.a| ≤ C*Real.exp (-c*p.H) ∧ |p.b| ≤ C*Real.exp (-c*p.H) := by
  obtain ⟨R,c,i,h⟩ := Orbit.high d
  let K : ℝ := 2+10^128*Real.exp (c*R)
  have s := Profile.scale_large
  have k : 0<K := by unfold K;positivity
  refine ⟨c,Profile.scaleBound*K,i,by positivity,fun p m => ?_⟩
  have u : |p.b| ≤ K*Real.exp (-c*p.H) := by
    rcases le_total R p.H with e|e
    · exact (h p e m).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le)
    have v : 1≤Real.exp (c*R)*Real.exp (-c*p.H) := by
      rw [←Real.exp_add,Real.one_le_exp_iff]
      nlinarith only [mul_le_mul_of_nonneg_left e i.le]
    unfold K
    linarith only [p.pitch,p.a_le,v,Real.exp_pos (-c*p.H)]
  constructor
  · rw [abs_div,abs_of_pos p.ap,div_le_iff₀ p.ap]
    have z : 1 ≤ Profile.scaleBound*p.a := by
      rw [Profile.scaleBound,add_mul,one_mul];linarith only [p.pitch,p.lower_a]
    calc
      _ ≤ 1*(K*Real.exp (-c*p.H)) := by rwa [one_mul]
      _ ≤ Profile.scaleBound*p.a*(K*Real.exp (-c*p.H)) :=
        mul_le_mul_of_nonneg_right z (by positivity)
      _ = _ := by ring
  exact u.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left k.le s) (Real.exp_pos _).le)

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.circuit_exponential_pitch

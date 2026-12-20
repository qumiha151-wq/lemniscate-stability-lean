import SolitonClassification.Ray.ClosedImmersion

/-! # Any positional period gives a constant angle increment -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

theorem deriv_period {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (d : ∀ t, HasDerivAt f (g t) t) {a : ℝ} (u : Function.Periodic f a) :
    Function.Periodic g a := by
  intro t
  have h : HasDerivAt (fun s => f (s+a)) (g (t+a)) t := by
    apply ((d _).scomp t ((hasDerivAt_id' t).add_const a)).congr_deriv
    rw [one_smul]
  rw [show (fun s => f (s+a)) = f from funext u] at h
  exact h.unique (d t)

theorem Shot.angle_period (x : Shot) {a : ℝ} (u : Function.Periodic x.X a) :
    spin (x.θ a) = 1 ∧ ∀ t, x.θ (t+a) = x.θ t + x.θ a := by
  have v := deriv_period x.dX u
  have k : Function.Periodic x.k a := by
    intro t
    have e := deriv_period x.dT v t
    rw [v t] at e
    have r := mul_right_cancel₀ (norm_ne_zero_iff.mp ((x.norm_T t).trans_ne one_ne_zero)) e
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero r)
  constructor
  · have j : spin (x.θ (0+a)) = spin (x.θ 0) := v 0
    rwa [zero_add,x.θ0,spin_zero] at j
  · let f (t) := x.θ (t+a) - x.θ t
    have d (t) : HasDerivAt f 0 t := by
      apply (((x.turn _).comp t ((hasDerivAt_id' t).add_const a)).sub (x.turn t)).congr_deriv
      rw [k t,mul_one,sub_self]
    intro t
    have h := is_const_of_deriv_eq_zero (f := f) (fun s => (d s).differentiableAt)
      (fun s => (d s).deriv) t 0
    simp only [f,x.θ0,zero_add,sub_zero] at h
    linarith only [h]

theorem periodic_max {a : ℝ} (j : 0 < a) {f : ℝ → ℝ} (c : Continuous f)
    (p : Function.Periodic f a) : ∃ s, ∀ t, f t ≤ f s := by
  obtain ⟨s,_,g⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr j.le) c.continuousOn
  refine ⟨s,?_⟩
  intro t
  obtain ⟨r,i,h⟩ := p.exists_mem_Ico j t 0
  rw [zero_add] at i
  rw [h]
  exact g (Ico_subset_Icc_self i)

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Shot.angle_period
#print axioms ClosedSimilarity.Limits.Ray.periodic_max

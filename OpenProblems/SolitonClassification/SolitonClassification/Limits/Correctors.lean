import SolitonClassification.Limits.MeanSpeed

/-! # Bounded primitives for the first two harmonics of the unit tangent -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits


open ClosedSimilarity.BernoulliGeometry


/-- Tangent in the oriented stress frame. -/
def wave (s : ℝ) : ℂ := (M s:ℂ)^2-Complex.I*(V s:ℂ)

theorem wave_unit (s : ℝ) : ‖wave s‖=1 := by
  have h : ‖wave s‖^2=1 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,wave,pow_two]
    simp [Complex.mul_re,Complex.mul_im]
    linarith [oval s]
  nlinarith [norm_nonneg (wave s)]

def P (s : ℝ) : ℂ := (excess s:ℂ)-Complex.I*(M s:ℂ)
def Q (s : ℝ) : ℂ := -2/3*((M s:ℂ)*(V s:ℂ)+Complex.I*(M s:ℂ)^3)

theorem P_d (s : ℝ) : HasDerivAt P (wave s-γ) s := by
  apply ((excess_d s).ofReal_comp.sub ((M_d s).ofReal_comp.const_mul Complex.I)).congr_deriv
  rw [Complex.ofReal_sub,Complex.ofReal_pow,wave]
  ring

theorem Q_d (s : ℝ) : HasDerivAt Q (wave s^2+1/3) s := by
  have i := (M_d s).ofReal_comp
  apply (((i.mul (V_d s).ofReal_comp).add
    ((i.pow 3).const_mul Complex.I)).const_mul (-2/3)).congr_deriv
  have j : (M s:ℂ)^4+(V s:ℂ)^2=1 := by exact_mod_cast oval s
  rw [wave,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_ofNat]
  linear_combination (1/3)*j-(V s:ℂ)^2*Complex.I_sq

theorem periodic_bound {f : ℝ → ℂ} (a : Continuous f) (p : Function.Periodic f cycle) :
    ∃ B : ℝ, ∀ s, ‖f s‖≤B := by
  obtain ⟨t,_,u⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr cycle_pos.le)
    a.norm.continuousOn
  refine ⟨‖f t‖,fun s => ?_⟩
  obtain ⟨r,h,e⟩ := p.exists_mem_Ico cycle_pos s 0
  rw [zero_add] at h
  rw [e]
  exact u (Ico_subset_Icc_self h)

theorem bound_P : ∃ B : ℝ, ∀ s, ‖P s‖≤B :=
  periodic_bound (continuous_iff_continuousAt.mpr fun s => (P_d s).continuousAt)
    (fun s => by rw [P,P,excess_p s,M_p s])

theorem bound_Q : ∃ B : ℝ, ∀ s, ‖Q s‖≤B :=
  periodic_bound (continuous_iff_continuousAt.mpr fun s => (Q_d s).continuousAt)
    (fun s => by rw [Q,Q,M_p s,V_p s])

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.P_d
#print axioms ClosedSimilarity.Limits.Q_d
#print axioms ClosedSimilarity.Limits.bound_P
#print axioms ClosedSimilarity.Limits.bound_Q

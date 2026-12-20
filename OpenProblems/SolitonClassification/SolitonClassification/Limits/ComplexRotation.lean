import SolitonClassification.Limits.AutomaticCharts

/-! # The full complex rotation, including exactly resonant terms -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Selected
open Branch SlowStress

theorem doubled (x : ℝ) : spin (2*x)-1=spin x*↑(x*Real.sinc x:ℝ)*2*Complex.I := by
  have i : x*Real.sinc x=Real.sin x := by
    by_cases h : x=0
    · simp [h]
    rw [Real.sinc_of_ne_zero h,mul_div_cancel₀ _ h]
  have j : spin x-spin (-x)=2*↑(Real.sin x)*Complex.I := by
    rw [spin_eq,spin_eq,Real.cos_neg,Real.sin_neg]
    push_cast;ring
  rw [two_mul,spin_add,i,show spin x*↑(Real.sin x)*2*Complex.I=
    spin x*(2*↑(Real.sin x)*Complex.I) by ring,←j,mul_sub,←spin_add,←spin_add,
    add_neg_cancel,spin_zero]

theorem complex_scale {p : ℕ → Profile} {u : ℕ → ℝ} {a C : ℝ} {k : ℕ}
    (b : 1≤k) (e : |a|=k*π)
    (j : Tendsto (fun n => (p n).totalTurn (u n)) atTop (𝓝 a))
    (v : Tendsto (fun n => scaledError (p n) (u n) k) atTop (𝓝 C)) :
    Tendsto (fun n => (p n).marker (u n)) atTop (𝓝 (↑(C*(2*a):ℝ)*Complex.I)) := by
  have m : 0<(k:ℝ) := by exact_mod_cast (show 0<k from b)
  have h : a≠0 := abs_pos.mp (e.trans_gt (by positivity))
  have f : spin (2*a)=1 := by
    rw [spin_integral]
    rcases lt_or_gt_of_ne h with c|c
    · rw [abs_of_neg c] at e
      exact ⟨-(k:ℤ),by push_cast;linarith only [e]⟩
    rw [abs_of_pos c] at e
    exact ⟨k,by push_cast;rw [e];ring⟩
  have t := j.sub_const a
  rw [sub_self] at t
  have s : Continuous spin := by unfold spin;fun_prop
  have d := ((((v.mul_const (2*a)).mul ((Real.continuous_sinc.tendsto _).comp t)).ofReal.mul
    ((s.tendsto _).comp t)).mul_const Complex.I)
  rw [Real.sinc_zero,spin_zero,mul_one,mul_one] at d
  have r := j.div_const a
  rw [div_self h] at r
  apply d.congr'
  filter_upwards [r.eventually_const_lt zero_lt_one] with n z
  let x := (p n).totalTurn (u n)
  have g : spin (2*x)=spin (2*(x-a)) := by
    rw [show 2*x=2*(x-a)+2*a by ring,spin_add,f,mul_one]
  unfold x at g
  simp only [Function.comp_apply,scaledError,←e,←abs_div,abs_of_pos z,
    Profile.marker,g,doubled]
  have l := Complex.ofReal_ne_zero.mpr h
  push_cast
  field_simp

end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.doubled
#print axioms ClosedSimilarity.Limits.Selected.complex_scale

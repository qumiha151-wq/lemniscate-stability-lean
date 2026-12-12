import LengthGrowth.ActualFlow.MovingAverage

noncomputable section
open Set Filter Topology
namespace LengthGrowth.PhaseLimit

/-- A periodic balance law forces the torque and the radial error to
vanish pointwise. It suffices to bound the squared centered momentum
at a maximum, even when the drift H has unknown sign. -/
theorem torque_balance {L H : ℝ} (lp : 0 < L) (j e p Q : ℝ → ℝ)
    (pj : Function.Periodic j L) (pe : Function.Periodic e L)
    (dj : ∀ t, DifferentiableAt ℝ j t)
    (de : ∀ t, HasDerivAt e (2*(H-j t)) t)
    (law : ∀ t, Q t * deriv j t = j t*(H-j t) - (p t)^2) :
    ∀ t, j t = H ∧ p t = 0 := by
  let f (x : ℝ) := (2*j x-H)^2
  have df (x : ℝ) : HasDerivAt f (2*(2*j x-H)*(2*deriv j x)) x := by
    apply ((((dj x).hasDerivAt.const_mul 2).sub_const H).pow 2).congr_deriv
    norm_num
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  obtain ⟨z,_,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr lp.le) cf.continuousOn
  have top (x : ℝ) : f x ≤ f z := by
    obtain ⟨a,ha,eq⟩ := pj.exists_mem_Ico₀ lp x
    have h := mx (show a ∈ Icc 0 L from ⟨ha.1,ha.2.le⟩)
    change (2*j a-H)^2 ≤ f z at h
    rw [← eq] at h
    exact h
  have fm : IsLocalMax f z := by
    filter_upwards [] with x
    exact top x
  have bound : f z ≤ H^2 := by
    have eq := fm.hasDerivAt_eq_zero (df z)
    dsimp only [f]
    rcases mul_eq_zero.mp eq with left|right
    · rw [(mul_eq_zero.mp left).resolve_left (by norm_num)]
      simpa using sq_nonneg H
    · have h := law z
      rw [(mul_eq_zero.mp right).resolve_left (by norm_num),mul_zero] at h
      linarith only [h,sq_nonneg (p z)]
  have coercive (x : ℝ) : 2*(H-j x)^2 ≤ H*(2*(H-j x)) := by
    have h := (top x).trans bound
    dsimp only [f] at h
    linarith only [h]
  let g (x : ℝ) := H*e x
  have dg (x : ℝ) : HasDerivAt g (H*(2*(H-j x))) x := (de x).const_mul H
  have mon : Monotone g := by
    apply monotone_of_deriv_nonneg (fun x => (dg x).differentiableAt)
    intro x
    rw [(dg x).deriv]
    exact le_trans (by positivity) (coercive x)
  have lock (x : ℝ) : j x = H := by
    have low : IsLocalMin g x := by
      filter_upwards [lt_mem_nhds (show x-L<x by linarith)] with y hy
      have h := mon (show x ≤ y+L by linarith)
      simpa only [g,pe y] using h
    have h := low.hasDerivAt_eq_zero (dg x)
    nlinarith only [h,coercive x,sq_nonneg (H-j x)]
  intro x
  have h := law x
  have dj0 : deriv j x = 0 := by
    rw [show j = fun _ => H from funext lock]
    exact (hasDerivAt_const x H).deriv
  rw [dj0,mul_zero,lock,sub_self,mul_zero] at h
  exact ⟨lock x,by nlinarith only [h]⟩

end LengthGrowth.PhaseLimit
#print axioms LengthGrowth.PhaseLimit.torque_balance

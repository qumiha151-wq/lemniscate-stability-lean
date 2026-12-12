import SolitonClassification.CenteredFirstTurn

noncomputable section
open Set Real MeasureTheory
namespace ClosedSimilarity.PeriodicSupportProfile

theorem centered_half_marker {a b L l : ℝ} (z : PeriodicSupportProfile a b L)
    (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0) :
    z.k (l+L/2) = 0 ∧ z.p (l+L/2) = 0 ∧ z.q (l+L/2) = 0 := by
  obtain ⟨k,_,p,q⟩ := z.centered_inflection_reflection l kl pl ql (l-L/2)
  have hk := z.periodic_k (l-L/2)
  have hp := z.periodic_p (l-L/2)
  have hq := z.periodic_q (l-L/2)
  rw [show 2*l-(l-L/2) = l+L/2 by ring] at k p q
  rw [show l-L/2+L = l+L/2 by ring] at hk hp hq
  exact ⟨by linarith,by linarith,by linarith⟩

theorem half_absolute_turn {a b L l : ℝ} (z : PeriodicSupportProfile a b L)
    (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0) :
    (∫ s in (0:ℝ)..L,|z.k s|) = 2 * (∫ s in l..l+L/2,|z.k s|) := by
  have sym (s : ℝ) := (z.centered_inflection_reflection l kl pl ql s).1
  have per : Function.Periodic (fun t => |z.k t|) L := fun s => by simp only [z.periodic_k s]
  have shift := per.intervalIntegral_add_eq 0 (l-L/2)
  rw [zero_add,show l-L/2+L = l+L/2 by ring] at shift
  have same : (∫ s in l-L/2..l,|z.k s|) = ∫ s in l..l+L/2,|z.k s| := by
    calc
      _ = ∫ s in l-L/2..l,|z.k (2*l-s)| := by simp_rw [sym,abs_neg]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left (f:=fun s => |z.k s|),
        show 2*l-l = l by ring,show 2*l-(l-L/2) = l+L/2 by ring]
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (z.continuous_k.abs.intervalIntegrable (l-L/2) l) (z.continuous_k.abs.intervalIntegrable l (l+L/2))
  linarith only [shift,add,same]

theorem total_absolute_turn_bound {a b L : ℝ} (z : PeriodicSupportProfile a b L) (hL : 0 < L)
    (energy : L * (∫ s in (0:ℝ)..L,z.k s ^ 2) ≤ 16 * π ^ 2) :
    (∫ s in (0:ℝ)..L,|z.k s|) ≤ 4 * π := by
  have cs := LowBending.interval_integral_mul_sq_le (f:=fun _ : ℝ => (1:ℝ))
    continuous_const z.continuous_k.abs hL.le
  have h : (∫ s in (0:ℝ)..L,|z.k s|)^2 ≤ L * (∫ s in (0:ℝ)..L,z.k s ^ 2) := by
    simpa using cs
  nlinarith only [h,energy,pi_pos]

/-- The absolute-turn threshold is enough. Every extra zero consumes
strictly more than pi on both sides of the half-period. -/
theorem no_extra_zero {a L l : ℝ} (z : PeriodicSupportProfile a 0 L)
    (hL : 0 < L) (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0)
    (absolute : (∫ s in (0:ℝ)..L,|z.k s|) ≤ 4 * π) :
    ∀ s ∈ Ioo l (l+L/2), z.k s ≠ 0 := by
  obtain ⟨kr,pr,qr⟩ := z.centered_half_marker kl pl ql
  intro s hs zero
  have left := z.centered_zero_cost hL hs.1 kl pl ql zero
  have right := z.zero_centered_cost hL hs.2 zero kr pr qr
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (z.continuous_k.abs.intervalIntegrable l s) (z.continuous_k.abs.intervalIntegrable s (l+L/2))
  linarith only [left,right,add,absolute,z.half_absolute_turn kl pl ql]

theorem centered_half_sign {a L l : ℝ} (z : PeriodicSupportProfile a 0 L)
    (hL : 0 < L) (kl : z.k l = 0) (pl : z.p l = 0) (ql : z.q l = 0)
    (energy : L * (∫ s in (0:ℝ)..L,z.k s ^ 2) ≤ 16 * π ^ 2) :
    (∀ s ∈ Ioo l (l+L/2), 0 < z.k s) ∨ (∀ s ∈ Ioo l (l+L/2), z.k s < 0) := by
  have nz := z.no_extra_zero hL kl pl ql (z.total_absolute_turn_bound hL energy)
  by_cases positive : ∀ s ∈ Ioo l (l+L/2), 0 < z.k s
  · exact Or.inl positive
  push Not at positive
  obtain ⟨u,hu,ku⟩ := positive
  right
  intro t ht
  by_contra! kt
  obtain ⟨s,hs,zero⟩ := isPreconnected_Ioo.intermediate_value hu ht z.continuous_k.continuousOn
    (show (0:ℝ) ∈ Icc (z.k u) (z.k t) from ⟨ku,kt⟩)
  exact nz s hs zero

end ClosedSimilarity.PeriodicSupportProfile
#print axioms ClosedSimilarity.PeriodicSupportProfile.no_extra_zero
#print axioms ClosedSimilarity.PeriodicSupportProfile.centered_half_sign

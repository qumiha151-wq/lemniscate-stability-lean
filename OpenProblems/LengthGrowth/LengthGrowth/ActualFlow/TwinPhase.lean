import LengthGrowth.ActualFlow.ArcTruncate

/-! Sharing one curvature cutoff between the two circular ends.
Signed interval integrals cover both orders of the two lengths. -/

noncomputable section
open MeasureTheory Set Real
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem flat_integral {a b : ℝ} {k : ℝ → ℝ} (h : ∀ s ∈ uIcc a b, k s = 1) :
    (∫ s in a..b, k s) = b-a := by
  rw [intervalIntegral.integral_congr (g := fun _ => 1) h,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Extension through an integer number of half circles multiplies the
tangential position by the parity sign. Only the segment between endpoints
is required to have unit curvature. -/
theorem twin_flat {R R' : ℝ} {n : ℤ} (hn : R-R' = (n:ℝ)*π)
    {k : ℝ → ℝ} (hk : Continuous k) (hf : ∀ x ∈ uIcc R' R, k x = 1) :
    ((∫ x in (0:ℝ)..R, k x) - (∫ x in (0:ℝ)..R', k x) = (n:ℝ)*π) ∧
    position R k = cos ((n:ℝ)*π) * position R' k ∧
    position R k + cos ((n:ℝ)*π) * position R' k = 2 * position R k := by
  have angle (x : ℝ) : phase R k x = phase R' k x + (n:ℝ)*π := by
    rw [phase, phase, ← intervalIntegral.integral_add_adjacent_intervals
      (hk.intervalIntegrable x R') (hk.intervalIntegrable R' R), flat_integral hf, hn]
  have end_phase (x : ℝ) (hx : x ∈ uIcc R' R) : phase R k x = R-x :=
    flat_integral fun s hs => hf s (uIcc_subset_uIcc hx right_mem_uIcc hs)
  have tail : (∫ x in R'..R, cos (phase R k x)) = 0 := by
    have d (x : ℝ) : HasDerivAt (fun y => -sin (R-y)) (cos (R-x)) x := by
      exact ((hasDerivAt_id' x).const_sub R).sin.neg.congr_deriv (by ring)
    calc
      _ = ∫ x in R'..R, cos (R-x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        simp only [end_phase x hx]
      _ = -sin (R-R) - -sin (R-R') :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
          ((continuous_cos.comp (continuous_const.sub continuous_id)).intervalIntegrable R' R)
      _ = 0 := by rw [sub_self, hn, sin_zero, sin_int_mul_pi]; ring
  have pos : position R k = cos ((n:ℝ)*π) * position R' k := by
    have c : Continuous (fun x => cos (phase R k x)) := continuous_cos.comp (phase_cont R hk)
    rw [position, ← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable 0 R') (c.intervalIntegrable R' R), tail, add_zero,
      position, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [angle x, cos_add, sin_int_mul_pi, mul_zero, sub_zero]
    exact mul_comm _ _
  refine ⟨?_, pos, ?_⟩
  · have d := angle 0
    unfold phase at d
    linarith
  · rw [← pos, two_mul]

theorem twin_phase {R R' : ℝ} {n : ℤ} (hR : 1 ≤ R) (hR' : R/2 ≤ R')
    (hn : R-R' = (n:ℝ)*π) {k : ℝ → ℝ} (hk : Continuous k)
    (hflat : ∀ x ∈ Ici (R/2), k x = 1) :
    ((∫ x in (0:ℝ)..R, k x) - (∫ x in (0:ℝ)..R', k x) = (n:ℝ)*π) ∧
    position R k = cos ((n:ℝ)*π) * position R' k ∧
    position R k + cos ((n:ℝ)*π) * position R' k = 2 * position R k := by
  apply twin_flat hn hk
  intro x hx
  exact hflat x ((le_min hR' (show R/2 ≤ R by linarith)).trans hx.1)

theorem truncated_twin_phase (a : Profile) {R R' : ℝ} {n : ℤ}
    (hR : 1 ≤ R) (hR' : R/2 ≤ R') (hn : R-R' = (n:ℝ)*π) :
    ((∫ x in (0:ℝ)..R, truncated a R x) - (∫ x in (0:ℝ)..R', truncated a R x) = (n:ℝ)*π) ∧
    position R (truncated a R) = cos ((n:ℝ)*π) * position R' (truncated a R) ∧
    position R (truncated a R) + cos ((n:ℝ)*π) * position R' (truncated a R) =
      2 * position R (truncated a R) := by
  apply twin_phase hR hR' hn (truncated_cont a R)
  intro x hx
  rw [truncated, core_zero hR (show R/5 ≤ x by linarith [show R/2 ≤ x from hx]),
    zero_mul, add_zero]

#print axioms twin_flat
#print axioms twin_phase
#print axioms truncated_twin_phase

end LengthGrowth.RotatingFront.Rows.Join

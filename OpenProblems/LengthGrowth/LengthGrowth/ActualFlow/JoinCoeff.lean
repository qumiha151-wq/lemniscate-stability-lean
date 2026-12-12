import LengthGrowth.ActualFlow.JoinSplit
import LengthGrowth.ActualFlow.JoinLeibniz

/-! Real coefficient fields for the localized fourth order commutator. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

def errCoeff (L w b x : ℝ) (i : Fin 5) : ℝ :=
  let d := fun n => iteratedDeriv n (cutoff L) x
  ![rate L w x + d 4 + (5/2)*d 2 - b*d 1, 4*d 3 + 5*d 1, 6*d 2, 4*d 1, 0] i

@[simp] theorem errCoeff_four (L w b x : ℝ) : errCoeff L w b x 4 = 0 := rfl

theorem residual_linear (L w b x : ℝ) (u : Fin 5 → ℂ) :
    residual L w b x u = ∑ i : Fin 5, (errCoeff L w b x i : ℂ) * u i := by
  rw [residual_eq]
  simp [Fin.sum_univ_succ, errCoeff, cjet]
  ring

theorem errCoeff_cont {L : ℝ → ℝ} (hc : Continuous L) (hL : ∀ t, 1 ≤ L t) (w b : ℝ)
    (i : Fin 5) : Continuous (fun p : ℝ × ℝ => errCoeff (L p.1) w b p.2 i) := by
  have d := cutoff_deriv_cont hc hL
  fin_cases i
  · exact (((rate_cont hc hL w).add (d 4)).add (continuous_const.mul (d 2))).sub
      (continuous_const.mul (d 1))
  · exact (continuous_const.mul (d 3)).add (continuous_const.mul (d 1))
  · exact continuous_const.mul (d 2)
  · exact continuous_const.mul (d 1)
  · exact continuous_const

theorem residual_single (L w b x : ℝ) (i : Fin 5) :
    residual L w b x (Pi.single i 1) = (errCoeff L w b x i : ℂ) := by
  rw [residual_linear]
  simp [Pi.single_apply]

theorem errCoeff_bound {L : ℝ} (hL : 1 ≤ L) (w b x : ℝ) (i : Fin 5) :
    |errCoeff L w b x i| ≤ 24 * bound * (1 + |b| + |w|) / L := by
  have h := residual_bound hL w b x (Pi.single i 1)
  rwa [residual_single, Complex.norm_real, Real.norm_eq_abs, Pi.norm_single, norm_one,
    mul_one] at h

theorem errCoeff_out {L x : ℝ} (hL : 1 ≤ L) (w b : ℝ)
    (hx : x ≤ 11*L/20 ∨ 3*L/4 ≤ x) (i : Fin 5) : errCoeff L w b x i = 0 := by
  have h := residual_out hL w b hx (Pi.single i 1)
  rwa [residual_single, Complex.ofReal_eq_zero] at h

#print axioms residual_linear
#print axioms errCoeff_cont
#print axioms errCoeff_bound
#print axioms errCoeff_out

end LengthGrowth.RotatingFront.Rows.Join

import LengthGrowth.ActualFlow.LoopInitial

/-! The weighted time derivative of the projected tangent for
absolutely continuous length and angle. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

def fluxDensity (l d θ h : ℝ) (t : ℝ) : ℝ :=
  Real.exp (t/2) * ((l/2+d)*Real.cos θ - l*h*Real.sin θ)

variable {T : ℝ} {l d θ h : ℝ → ℝ}

private theorem flux_ac (hl : AbsolutelyContinuousOnInterval l 0 T)
    (ha : AbsolutelyContinuousOnInterval θ 0 T) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (t/2)*l t*Real.cos (θ t)) 0 T := by
  have he : ContDiff ℝ 1 (fun t : ℝ => Real.exp (t/2)) := by fun_prop
  exact (he.contDiffOn.absolutelyContinuousOnInterval.mul hl).mul
    (ac_contraction ha Real.cos Real.abs_cos_sub_cos_le)

theorem flux_deriv {t : ℝ} (hl : HasDerivAt l (d t) t) (ha : HasDerivAt θ (h t) t) :
    HasDerivAt (fun r => Real.exp (r/2)*l r*Real.cos (θ r))
      (fluxDensity (l t) (d t) (θ t) (h t) t) t := by
  have he := ((hasDerivAt_id' t).div_const 2).exp
  refine ((he.mul hl).mul ha.cos).congr_deriv ?_
  rw [Pi.mul_apply, fluxDensity]
  ring

private theorem flux_ae
    (eq : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → HasDerivAt l (d t) t ∧ HasDerivAt θ (h t) t) :
    deriv (fun r => Real.exp (r/2)*l r*Real.cos (θ r)) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t => fluxDensity (l t) (d t) (θ t) (h t) t := by
  filter_upwards [ae_restrict_of_ae eq, ae_restrict_of_ae (volume.ae_ne T),
    ae_restrict_mem measurableSet_Ioc] with t ht hn hmem
  obtain ⟨h₀, h₁⟩ := ht ⟨hmem.1, lt_of_le_of_ne hmem.2 hn⟩
  exact (flux_deriv (d := d) (h := h) h₀ h₁).deriv

theorem clock_integrable (hT : 0 ≤ T) (hl : AbsolutelyContinuousOnInterval l 0 T)
    (ha : AbsolutelyContinuousOnInterval θ 0 T)
    (eq : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → HasDerivAt l (d t) t ∧ HasDerivAt θ (h t) t) :
    IntervalIntegrable (fun t => fluxDensity (l t) (d t) (θ t) (h t) t) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (flux_ac hl ha).intervalIntegrable_deriv.1.congr (flux_ae eq)

theorem flux_clock (hT : 0 ≤ T) (hl : AbsolutelyContinuousOnInterval l 0 T)
    (ha : AbsolutelyContinuousOnInterval θ 0 T)
    (eq : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → HasDerivAt l (d t) t ∧ HasDerivAt θ (h t) t) :
    Real.exp (T/2)*l T*Real.cos (θ T) - Real.exp (0/2)*l 0*Real.cos (θ 0) =
      ∫ t in (0:ℝ)..T, fluxDensity (l t) (d t) (θ t) (h t) t := by
  refine (flux_ac hl ha).integral_deriv_eq_sub.symm.trans ?_
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact integral_congr_ae (flux_ae eq)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.clock_integrable
#print axioms LengthGrowth.RotatingFront.Rows.Join.flux_clock


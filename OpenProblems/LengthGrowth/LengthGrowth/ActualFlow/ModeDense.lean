import LengthGrowth.ActualFlow.ModePair
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Density of polynomials in cos(πz) on the closed unit interval.
An orthogonal continuous function has zero square integral, hence
vanishes at every point including the endpoints. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

theorem mode_dense {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ P : Polynomial ℝ,
      (∫ z in Ioc (0:ℝ) 1, g z * P.eval (Real.cos (Real.pi*z))) = 0)
    (z : ℝ) (hz : z ∈ Icc 0 1) : g z = 0 := by
  let F := fun y => g (Real.arccos y / Real.pi)
  have hF : Continuous F := hg.comp (Real.continuous_arccos.div_const _)
  have he (x : ℝ) (hx : x ∈ Icc 0 1) : F (Real.cos (Real.pi*x)) = g x := by
    have h₀ := mul_nonneg Real.pi_pos.le hx.1
    have h₁ := mul_le_of_le_one_right Real.pi_pos.le hx.2
    unfold F
    rw [Real.arccos_cos h₀ h₁,mul_div_cancel_left₀ _ Real.pi_pos.ne']
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let A := ∫ x, (g x)^2 ∂μ
  let B := ∫ x, |g x| ∂μ
  have hi : Integrable (fun x => (g x)^2) μ := ((hg.pow 2).intervalIntegrable 0 1).1
  have hj : Integrable (fun x => |g x|) μ := (hg.abs.intervalIntegrable 0 1).1
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  have hzero : A = 0 := by
    by_contra hne
    have ha := lt_of_le_of_ne hA (Ne.symm hne)
    let ε := A / (B+1)
    have hε : 0 < ε := by unfold ε; positivity
    obtain ⟨P,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 F hF.continuousOn ε hε
    let q := fun x => P.eval (Real.cos (Real.pi*x))
    have hq : Continuous q := P.continuous.comp (Real.continuous_cos.comp
      ((continuous_const (y := Real.pi)).mul continuous_id'))
    have hk : Integrable (fun x => g x * q x) μ := ((hg.mul hq).intervalIntegrable 0 1).1
    have hbound : (∫ x, (g x)^2 - g x * q x ∂μ) ≤ ∫ x, ε * |g x| ∂μ := by
      apply integral_mono_ae (hi.sub hk) (hj.const_mul ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hpx := hp (Real.cos (Real.pi*x)) ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
      rw [he x (Ioc_subset_Icc_self hx)] at hpx
      calc
        _ = (q x - g x) * (-g x) := by simp only [Pi.sub_apply]; ring
        _ ≤ |(q x - g x) * (-g x)| := le_abs_self _
        _ ≤ _ := by
          rw [abs_mul,abs_neg]
          exact mul_le_mul_of_nonneg_right hpx.le (abs_nonneg _)
    have hm : (∫ x, g x * q x ∂μ) = 0 := h P
    rw [integral_sub hi hk,hm,sub_zero,integral_const_mul] at hbound
    change A ≤ ε * B at hbound
    have hm' : ε * (B+1) = A := div_mul_cancel₀ _ (by positivity)
    linarith
  have hae : (fun x => (g x)^2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hzero
  have hge : g =ᵐ[volume.restrict (Icc 0 1)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hae] with x hx
    exact sq_eq_zero_iff.mp hx
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hge hg.continuousOn continuousOn_const hz

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_dense


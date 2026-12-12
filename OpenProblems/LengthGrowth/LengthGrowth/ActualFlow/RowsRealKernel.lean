import LengthGrowth.ActualFlow.ShortLocalization

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows
open Matching Quarter

/-- Restrict both variables of the real triangular kernel to positive
arclength and include its values in the complex scalar field. -/
theorem complex_kernel {a : Profile} (h : Localized a) :
    MemLp (fun z => (integralKernel a.k z : ℂ)) 2
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  rw [Measure.prod_restrict]
  exact (h.kernel.restrict _).ofReal (K:=ℂ)

/-- A real representative on the half-line gives exactly the unrestricted
real integral. The wedge forces the integrand to vanish at nonpositive r. -/
theorem real_action (u v : ℝ → ℝ) (d : Lp ℂ 2 (volume.restrict (Ioi (0:ℝ))))
    (hd : ⇑d =ᵐ[volume.restrict (Ioi (0:ℝ))] fun s => (v s : ℂ)) (s : ℝ) :
    (∫ r : ℝ, (integralKernel u (s,r) : ℂ) * d r ∂(volume.restrict (Ioi (0:ℝ)))) =
      Complex.ofReal (∫ r : ℝ, integralKernel u (s,r) * v r) := by
  calc
    _ = ∫ r in Ioi (0:ℝ), ((integralKernel u (s,r) * v r : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hd] with r hr
      rw [hr,Complex.ofReal_mul]
    _ = _ := by
      rw [integral_complex_ofReal]
      congr 1
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro r hr
      have hw : (s,r) ∉ wedge := fun h => hr h.1
      rw [integralKernel,triangle,indicator_of_notMem hw,zero_mul]

end LengthGrowth.RotatingFront.Rows
#print axioms LengthGrowth.RotatingFront.Rows.complex_kernel
#print axioms LengthGrowth.RotatingFront.Rows.real_action

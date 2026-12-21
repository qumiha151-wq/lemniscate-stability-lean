import LengthGrowth.TwoEnds.ProjectionPrimitive
import LengthGrowth.ActualFlow.StripTime

/-! # Integrate cosine modes in time on positive compact subintervals -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann


namespace Data
variable (M : Data) {ξ : ℝ}

variable {a T : ℝ} {n : ℕ}

variable {z : ℝ}

private theorem swap_modes {V : ℝ → ℝ → ℝ} (hT : s ≤ T) (hv : Continuous (Function.uncurry V))
    (ξ : ℝ) :
    (∫ t in s..T, cosMode ξ (V t)) =
      cosMode ξ (fun z => ∫ r in s..T, V r z) := by
  let F (t z : ℝ) := V t z * cos (ξ*z)
  have hc : Continuous (Function.uncurry F) := hv.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc s T)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold cosMode
  rw [intervalIntegral.integral_of_le hT,integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change (∫ r in Ioc s T, V r z * cos (ξ*z)) = (∫ r in s..T, V r z) * cos (ξ*z)
  rw [intervalIntegral.integral_of_le hT,integral_mul_const]

theorem Solution.mode_change (h : M.Solution) (hs : 0 < s) (hT : s ≤ T) (j : sin ξ = 0) :
    cosMode ξ (M.V T - M.V s) = ∫ t in s..T, M.rate ξ t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (h.toRegular.mode M ξ).continuousOn
    (fun t ht => h.equation ξ j t (hs.trans ht.1)) ((h.toRegular.rate M ξ).intervalIntegrable s T)]
  have c : Continuous (fun z => cos (ξ*z)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id')
  have p := read_mem c 1
  simp only [mode,cosMode,Pi.sub_apply,sub_mul]
  rw [integral_sub (f := fun z => M.V T z * cos (ξ*z)) (g := fun z => M.V s z * cos (ξ*z))
    ((read_mem (h.curvature.uncurry_left T) 1).integrable_mul p)
    ((read_mem (h.curvature.uncurry_left s) 1).integrable_mul p)]

theorem extend_rectangle {V : ℝ → ℝ → ℝ} (hT : s ≤ T)
    (hv : ContinuousOn (Function.uncurry V) (Icc s T ×ˢ Icc (0:ℝ) 1)) :
    ∃ U : ℝ → ℝ → ℝ, Continuous (Function.uncurry U) ∧
      ∀ t ∈ Icc s T, ∀ z ∈ Icc (0:ℝ) 1, U t z = V t z := by
  let U (t z : ℝ) := V (max s (min t T)) (max 0 (min z 1))
  have hπ : Continuous (fun p : ℝ × ℝ => (max s (min p.1 T),max 0 (min p.2 1))) := by fun_prop
  have hc : Continuous (Function.uncurry U) := hv.comp_continuous hπ (fun _ =>
      ⟨⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩,
       ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩⟩)
  have hu (t : ℝ) (ht : t ∈ Icc s T) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : U t z = V t z := by
    unfold U
    rw [min_eq_left ht.2,max_eq_right ht.1,min_eq_left hz.2,max_eq_right hz.1]
  exact ⟨U,hc,hu⟩

theorem Solution.primitive (h : M.Solution) (hs : 0 < s) (hT : s ≤ T) :
    ∃ U : ℝ → ℝ → ℝ, Continuous (Function.uncurry U) ∧
      (∀ t ∈ Icc s T, ∀ z ∈ Icc (0:ℝ) 1, U t z = M.rhs t z) ∧
      ∀ t ∈ Icc s T, ∀ z ∈ Icc (0:ℝ) 1, M.V t z - M.V s z = ∫ r in s..t, U r z := by
  obtain ⟨U,hc,hu⟩ := extend_rectangle hT (h.rhs_cont M hs hT)
  refine ⟨U,hc,hu,?_⟩
  intro t ht z hz
  suffices j : EqOn (M.V t - M.V s) (fun z => ∫ r in s..t, U r z) (Icc 0 1) from j hz
  have hc' : Continuous (Function.uncurry (fun z r => U r z)) := hc.comp continuous_swap
  have hp : Continuous (fun z => ∫ r in s..t, U r z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc' s t
  apply uniqueness ((h.curvature.uncurry_left t).sub (h.curvature.uncurry_left s)) hp
  intro i
  have e : sin (harm i) = 0 := Real.sin_nat_mul_pi i
  rw [h.mode_change M hs ht.1 e,← swap_modes ht.1 hc]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  rw [← h.projected M (hs.trans_le hr.1) e]
  unfold cosMode
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [hu r ⟨hr.1,hr.2.trans ht.2⟩ y (Ioc_subset_Icc_self hy)]

end Data
end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.Data.Solution.primitive

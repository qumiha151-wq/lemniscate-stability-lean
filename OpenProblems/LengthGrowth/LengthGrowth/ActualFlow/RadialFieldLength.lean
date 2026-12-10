import LengthGrowth.ActualFlow.RadialFourierInversion
import LengthGrowth.ActualFlow.RadialProjectedPDE
import LengthGrowth.ActualFlow.RadialInitialLength

noncomputable section
open Set Filter Topology
open scoped ContDiff
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.Coefficients

def coefficients (H : ℝ → ℝ → ℂ) (n : ℤ) (s : ℝ) := coeff (H s) n

/-- The hypotheses are a pointwise evolution of the angular field, local
spectral regularity, and its nonlinear Fourier estimate before an exit.
The length in the conclusion uses the original physical profile itself. -/
theorem field_length_limit {m K : ℝ} (hm : 0 < m) (H N : ℝ → ℝ → ℂ)
    (ch : ContinuousOn (fun z : ℝ×ℝ => H z.1 z.2) (Ioi 0 ×ˢ Icc 0 period))
    (ct : ContinuousOn (fun z : ℝ×ℝ => radialTimeRhs m (N z.1) (H z.1) z.2) (Ioi 0 ×ˢ Icc 0 period))
    (cn : ∀ t, 0 < t → Continuous (N t)) (per : ∀ t, 0 < t → Function.Periodic (H t) period)
    (smooth : ∀ t, 0 < t → ContDiff ℝ ∞ (H t))
    (pde : ∀ t, 0 < t → ∀ x ∈ Icc 0 period,
      HasDerivAt (fun s => H s x) (radialTimeRhs m (N t) (H t) x) t)
    (reg : RegularSeries (fun i => weight (coverFreq m i)) (coefficients H))
    (reg5 : RegularSeries (fun i => weight (coverFreq m i)^5) (coefficients H))
    (regG : RegularSeries (fun i => weight (coverFreq m i)) (coefficients N))
    (initial : seriesMass (fun i => weight (coverFreq m i)) (coefficients H) 0 < basinRadius)
    (nonlinear : ∀ t, 0 < t → seriesMass (fun i => weight (coverFreq m i)) (coefficients H) t < basinRadius →
      seriesMass (fun i => weight (coverFreq m i)) (coefficients N) t ≤
      seriesMass (fun i => weight (coverFreq m i)^5) (coefficients H) t / 512)
    (R τ : ℝ → ℝ) (radius : ∀ t, 0 < R t) (scale : ∀ t,0<t → (R t)^4=K+2*t)
    (clock : Tendsto τ atTop atTop) :
    Tendsto (fun t => materialLength (scalePosition (R t)
        (polarPosition (fun y => 1 + (H (τ t) (y/m)).re))) (period*m) ^ 4/t) atTop
      (𝓝 (2*(period*m)^4)) := by
  let w := fun n => weight (coverFreq m n)
  have ode (n : ℤ) (t : ℝ) (ht : 0 < t) := project_radial_pde (I:=Ioi 0) (t:=t)
    m isOpen_Ioi ch ct cn per smooth pde ht n
  obtain ⟨_,lim⟩ := length_from_initial_forcing (coverFreq m) (coefficients H) (coefficients N)
    reg reg5 regG initial ode nonlinear (mul_nonneg period_pos.le hm.le) R τ radius scale clock
  apply lim.congr'
  filter_upwards [clock.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  have s : Summable (fun n => ‖coeff (H (τ t)) n‖) := Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ weight (coverFreq m n) by
      unfold weight; linarith [abs_nonneg (coverFreq m n)])) (reg.atTime (τ t))
  have eq (y : ℝ) := height_at_physical_angle (H (τ t)) (smooth _ ht).continuous (per _ ht) s m y
  simp only [coefficients] at *
  simp_rw [eq]

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.field_length_limit

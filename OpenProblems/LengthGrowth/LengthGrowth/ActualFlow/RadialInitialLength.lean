import LengthGrowth.ActualFlow.RadialInitialBudget
import LengthGrowth.ActualFlow.RadialFourierLength
import LengthGrowth.ActualFlow.RadialTimeIntegral

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Interval
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

def seriesMass {ι : Type*} (w : ι → ℝ) (C : ι → ℝ → ℂ) (t : ℝ) := ∑'i,w i*‖C i t‖

/-- Joint regularity and absolute summability on finite time intervals.
There is no uniform-in-time bound on the size of these norms. -/
structure RegularSeries {ι : Type*} (w : ι → ℝ) (C : ι → ℝ → ℂ) : Prop where
  mode : ∀ i, ContinuousOn (C i) (Ici 0)
  mass : ContinuousOn (seriesMass w C) (Ici 0)
  atTime : ∀ t, Summable (fun i => w i*‖C i t‖)
  onInterval : ∀ a b, 0 ≤ a → a ≤ b → Summable (fun i => w i*(∫ t in a..b, ‖C i t‖))

/-- Initial-data estimate for a reconstructed smooth spectral solution. The
only nonlinear estimate is required while its slope mass is below the
explicit radius. Global slope control, its decay, and the sharp physical
length asymptotic are conclusions. -/
theorem length_from_initial_forcing {ι : Type*} [Countable ι]
    (freq : ι → ℝ) (C G : ι → ℝ → ℂ)
    (reg : RegularSeries (fun i => weight (freq i)) C)
    (reg5 : RegularSeries (fun i => weight (freq i)^5) C)
    (regG : RegularSeries (fun i => weight (freq i)) G)
    (initial : seriesMass (fun i => weight (freq i)) C 0 < basinRadius)
    (ode : ∀ i t, 0 < t → HasDerivAt (C i) (G i t - symbol (freq i) • C i t) t)
    (nonlinear : ∀ t, 0 < t → seriesMass (fun i => weight (freq i)) C t < basinRadius →
        seriesMass (fun i => weight (freq i)) G t ≤ seriesMass (fun i => weight (freq i)^5) C t / 512)
    {P K : ℝ} (period : 0 ≤ P) (R τ : ℝ → ℝ) (radius : ∀ t, 0 < R t)
    (scale : ∀ t, 0 < t → (R t)^4=K+2*t) (clock : Tendsto τ atTop atTop) :
    (∀ t, 0 ≤ t → seriesMass (fun i => weight (freq i)) C t < basinRadius) ∧
    Tendsto (fun t => materialLength (scalePosition (R t)
        (polarPosition (fun y => 1+radialHeight freq (fun i => C i (τ t)) y))) P ^ 4 / t)
      atTop (𝓝 (2*P^4)) := by
  let w := fun i => weight (freq i)
  have wp (i) : 0 ≤ w i := by dsimp [w,weight]; positivity
  have pos (t : ℝ) : 0 ≤ seriesMass w C t := tsum_nonneg (fun i => mul_nonneg (wp i) (norm_nonneg _))
  have budget : ∀ a b, 0 ≤ a → a ≤ b → (∀ x ∈ Ioo a b, seriesMass w C x < basinRadius) →
        seriesMass w C b + (∫ x in a..b, seriesMass w C x)/512 ≤ seriesMass w C a := by
    intro a b ha ab hsmall
    have interval : Icc a b ⊆ Ici 0 := fun _ h => ha.trans h.1
    have cc (i) := (reg.mode i).mono interval
    have gc (i) := (regG.mode i).mono interval
    apply slope_mass_budget freq C G ab cc gc (fun i t ht => ode i t (ha.trans_lt ht.1))
      (reg.atTime a) (regG.onInterval a b ha ab)
    rw [← mode_time_integral w wp G ab gc (regG.onInterval a b ha ab),
      ← mode_time_integral (fun i => w i^5) (fun i => pow_nonneg (wp i) _) C ab cc (reg5.onInterval a b ha ab)]
    change (∫ t in a..b, seriesMass w G t) ≤ (∫ t in a..b, seriesMass (fun i => w i^5) C t)/512
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on_of_le_Ioo ab ((regG.mass.mono interval).intervalIntegrable_of_Icc ab)
      (((reg5.mass.mono interval).intervalIntegrable_of_Icc ab).div_const _)
    exact fun t ht => nonlinear t (ha.trans_lt ht.1) (hsmall t ht)
  obtain ⟨stay,_,lim⟩ := initial_budget_decay reg.mass (fun t _ => pos t) initial budget
  exact ⟨stay, fourier_length_limit freq (fun t i => C i (τ t)) period R radius scale
    (fun t => reg.atTime (τ t)) (lim.comp clock)⟩

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.length_from_initial_forcing

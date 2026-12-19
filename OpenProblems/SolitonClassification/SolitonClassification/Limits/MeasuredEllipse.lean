import SolitonClassification.Limits.MinimumStressLimit

/-! # Elliptic moments in terms of two measurements on the original curve -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Profile
variable (p : Profile)

def observedRatio := √p.minimumStress
def laps := |p.rotation|/(2*π)
def expectedLength := p.laps/omega0*ovalMoment p.observedRatio 1
def expectedBending := γ*(p.laps/omega0*ovalMoment p.observedRatio 3)
def expectedCount := 2*p.laps*(1+p.minimumStress)*kappaStar

structure Matches (ε : ℝ) : Prop where
  length : |p.length-p.expectedLength|<ε
  energy : |p.energy-p.expectedBending|<ε
  changes : |p.periodInflections-p.expectedCount|<ε
  allZeros : |p.distinct 0 p.length-p.expectedCount|<ε
  absolute : |p.absolute 0 p.length-π*p.expectedCount|<ε

theorem observed_range : p.observedRatio∈Icc (0:ℝ) 1 := by
  obtain ⟨x,_,i,_⟩ := p.least_stress
  exact ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (i.symm.trans_le (p.slow_unit x))⟩

end Profile

theorem moment_continuity {r : ℕ → ℝ} {s : ℝ} (h : Tendsto r atTop (𝓝 s))
    (k : ∀ n, r n∈Icc (0:ℝ) 1) (j : ℕ) :
    Tendsto (fun n => ovalMoment (r n) j) atTop (𝓝 (ovalMoment s j)) := by
  unfold ovalMoment
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (1:ℝ)) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun n => ((weight_cont (r n)).pow j).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_
    rw [norm_pow,Real.norm_eq_abs,abs_of_nonneg (show 0≤ovalWeight (r n) x from Real.sqrt_nonneg _)]
    exact pow_le_one₀ (Real.sqrt_nonneg _) (weight_upper (k n) _)
  refine Eventually.of_forall fun x _ => ?_
  have c : Continuous (fun t => ovalWeight t x^j) := by unfold ovalWeight;fun_prop
  exact (c.tendsto _).comp h

theorem difference_small {f g : ℕ → ℝ} {x ε : ℝ} (p : 0<ε)
    (i : Tendsto f atTop (𝓝 x)) (j : Tendsto g atTop (𝓝 x)) :
    ∀ᶠ n in atTop, |f n-g n|<ε := by
  have w := (i.sub j).abs
  rw [sub_self,abs_zero] at w
  exact w.eventually_lt_const p

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.moment_continuity
#print axioms ClosedSimilarity.Limits.Profile.observed_range

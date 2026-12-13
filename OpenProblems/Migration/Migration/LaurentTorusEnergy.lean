import Migration.LaurentSliceEnergy

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

/-- Temporal signal in one spatial Fourier component. -/
def traceMode (p : Series) (n : ℤ) (u : ℝ) := coeff (value p u) n

theorem traceMode_cont (p : Series) (n : ℤ) : Continuous (traceMode p n) := by
  unfold traceMode
  simp only [fiber_coeff]
  unfold Field.wave
  fun_prop

private theorem coeff_terms (p : Series) (s : Finset (ℤ × ℤ)) (j : ℤ) :
    coeff (fun u => ∑ k ∈ s, p k * Field.wave k.1 u) j =
      ∑ k ∈ s, if j=k.1 then p k else 0 := by
  trans ∑ k ∈ s, fourierCoeffOn Field.period_pos (fun u => p k * Field.wave k.1 u) j
  · change fourierCoeffOn Field.period_pos _ _ = _
    simp only [Field.coeff_integral, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (f:=fun k u =>
      Field.wave (-j) u * (p k * Field.wave k.1 u)), Finset.smul_sum]
    intro k _
    exact (show Continuous (fun u => Field.wave (-j) u * (p k * Field.wave k.1 u))
      by unfold Field.wave; fun_prop).intervalIntegrable ..
  · apply Finset.sum_congr rfl
    intro k _
    rw [fourierCoeffOn.const_mul,Field.coeff_wave]
    by_cases e : j=k.1 <;> simp [e]

theorem traceMode_coeff (p : Series) (n j : ℤ) :
    coeff (traceMode p n) j = p (j,n) := by
  unfold traceMode
  simp only [fiber_coeff, coeff_terms]
  rw [Finset.sum_eq_single (j,n)]
  · simp
  · intro k hk ne
    exact if_neg (fun e => ne (Prod.ext e.symm (Finset.mem_filter.mp hk).2))
  · intro hn
    simp only [fiber,Finset.mem_filter,Finsupp.mem_support_iff,ne_eq,and_true,not_not] at hn
    simp [hn]

theorem traceMode_energy (p : Series) (n : ℤ) :
    circleEnergy (traceMode p n) = ∑ k ∈ fiber p n, ‖p k‖^2 := by
  rw [←(circle_parseval (traceMode_cont p n)).tsum_eq]
  simp_rw [traceMode_coeff]
  rw [tsum_eq_sum (s:=(fiber p n).image Prod.fst), Finset.sum_image (fiber_injective p n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [←(Finset.mem_filter.mp hk).2]
  · intro j hj
    have z : p (j,n) = 0 := by
      by_contra ne
      exact hj (Finset.mem_image.mpr ⟨(j,n),Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr ne,rfl⟩,rfl⟩)
    simp [z]

theorem slice_cont (p : Series) : Continuous (fun u => circleEnergy (value p u)) := by
  simp_rw [circleEnergy_eq]
  exact continuous_finsetSum _ fun n _ => (traceMode_cont p n).norm.pow 2

/-- Two applications of Parseval give the *exact* squared energy.
The mean is in the phase variable, before the Chebyshev time change. -/
theorem torus_energy (p : Series) :
    Field.period⁻¹ * (∫ u in 0..Field.period, circleEnergy (value p u)) = squareMass p := by
  simp_rw [circleEnergy_eq]
  rw [intervalIntegral.integral_finsetSum (f:=fun n u => ‖coeff (value p u) n‖^2)
    (fun n _ => ((traceMode_cont p n).norm.pow 2).intervalIntegrable ..),
    Finset.mul_sum,←fiber_sum]
  exact Finset.sum_congr rfl fun n _ => traceMode_energy p n

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.torus_energy

import Migration.QuadraticLaurent

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

/-- Squared norm with the normalized measure on the parameter circle. -/
def circleEnergy (f : ℝ → ℂ) : ℝ := Field.period⁻¹ * ∫ x in 0..Field.period, ‖f x‖^2

theorem circle_parseval {f : ℝ → ℂ} (cf : Continuous f) :
    HasSum (fun n => ‖coeff f n‖^2) (circleEnergy f) := by
  have lp : MemLp f 2 (volume.restrict (Ioc 0 Field.period)) :=
    (memLp_two_iff_integrable_sq_norm cf.aestronglyMeasurable).mpr
      ((cf.norm.pow 2).intervalIntegrable 0 Field.period).1
  simpa only [circleEnergy, coeff, sub_zero, smul_eq_mul] using
    hasSum_sq_fourierCoeffOn Field.period_pos lp

def fiber (p : Series) (n : ℤ) := p.support.filter fun k => k.2 = n

theorem fiber_coeff (p : Series) (n : ℤ) (u : ℝ) :
    coeff (value p u) n = ∑ k ∈ fiber p n, p k * Field.wave k.1 u := by
  rw [coeff_value, fiber, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by simp [eq_comm]

theorem fiber_sum (p : Series) :
    ∑ n ∈ p.support.image Prod.snd, ∑ k ∈ fiber p n, ‖p k‖^2 = squareMass p :=
  Finset.sum_fiberwise_of_maps_to
    (fun _ h => Finset.mem_image_of_mem Prod.snd h) (fun i => ‖p i‖^2)

theorem circleEnergy_eq (p : Series) (u : ℝ) :
    circleEnergy (value p u) =
      ∑ n ∈ p.support.image Prod.snd, ‖coeff (value p u) n‖^2 := by
  rw [← (circle_parseval (value_cont p u)).tsum_eq]
  apply tsum_eq_sum
  intro n hn
  have z : fiber p n = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k h
    obtain ⟨hk,e⟩ := Finset.mem_filter.mp h
    exact hn (Finset.mem_image.mpr ⟨k,hk,e⟩)
  rw [fiber_coeff,z,Finset.sum_empty,norm_zero,zero_pow (by decide)]

theorem fiber_injective (p : Series) (n : ℤ) :
    InjOn Prod.fst (fiber p n : Set (ℤ × ℤ)) := by
  intro a ha b hb e
  exact Prod.ext e ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

theorem fiber_card {p : Series} {J : ℕ} (deg : ∀ k ∈ p.support, |k.1| ≤ (J:ℤ)) (n : ℤ) :
    (fiber p n).card ≤ 2*J+1 := by
  have h : (fiber p n).card ≤ (Finset.Icc (-(J:ℤ)) J).card := by
    apply Finset.card_le_card_of_injOn Prod.fst _ (fiber_injective p n)
    exact fun i hi => Finset.mem_Icc.mpr (abs_le.mp (deg i (Finset.mem_filter.mp hi).1))
  rw [Int.card_Icc] at h
  omega

/-- Cauchy–Schwarz costs only the number of temporal coefficients.
No spatial bandwidth enters this estimate. -/
theorem slice_energy {p : Series} {J : ℕ} (deg : ∀ k ∈ p.support, |k.1| ≤ (J:ℤ)) (u : ℝ) :
    circleEnergy (value p u) ≤ (2*(J:ℝ)+1) * squareMass p := by
  rw [circleEnergy_eq,←fiber_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [fiber_coeff]
  have card : ((fiber p n).card:ℝ) ≤ 2*(J:ℝ)+1 := by exact_mod_cast fiber_card deg n
  have h := Finset.sum_mul_sq_le_sq_mul_sq (fiber p n)
    (fun _ => (1:ℝ)) (fun k => ‖p k * Field.wave k.1 u‖)
  simp only [one_mul] at h
  have h' := (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le (fiber p n) (fun k => p k * Field.wave k.1 u)) 2).trans h
  simp only [one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,norm_mul,Field.norm_wave] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right card (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.slice_energy

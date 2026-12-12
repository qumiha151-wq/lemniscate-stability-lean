import Migration.QuadraticBoxes
import Migration.QuadraticLaurent

/-! The three coefficient energies imply a uniform bound on the entire
Laurent residual, including the error from the mean-free primitive. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.QuadraticTest
open MigrationGeometry.RestartDuhamel Laurent
open MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
set_option maxHeartbeats 1200000
variable {u q m r : Series}

theorem first_cost (h : QuadraticTest u q m r) :
    mass (squareSeries-u) ≤ 1/10^9 := by
  exact bound_by_energy h.first_box (by norm_num) (h.first.trans (by norm_num))

theorem second_cost (h : QuadraticTest u q m r) :
    mass (stressAt u-m-dx q) ≤ 1/1000 := by
  exact bound_by_energy h.second_box (by norm_num) (h.second.trans (by norm_num))

theorem third_cost (h : QuadraticTest u q m r) :
    mass (forcingAt u q-r) ≤ 1 := by
  exact bound_by_energy h.third_box (by norm_num) (h.third.trans (by norm_num))

private theorem sq_cost : mass squareSeries ≤ 932000 := by
  exact (mass_convolve ..).trans ((mul_le_mul kernel_table.slope kernel_table.slope
    (mass_nonneg _) (by norm_num)).trans (by norm_num))

theorem witness_cost (h : QuadraticTest u q m r) : mass u ≤ 933000 := by
  have e : u = squareSeries - (squareSeries-u) := by abel
  rw [e]
  exact (mass_sub ..).trans ((add_le_add sq_cost h.first_cost).trans (by norm_num))

theorem stress_cost (h : QuadraticTest u q m r) :
    mass (stressSeries-stressAt u) ≤ 1/1000 := by
  have e : stressSeries-stressAt u =
      scale (-(1/2)) (convolve squareSeries squareSeries - convolve u u) := by
    apply Finsupp.ext
    intro k
    simp only [stressSeries,stressAt,Finsupp.sub_apply,scale,twist_apply]
    ring
  rw [e,square_diff]
  apply (mass_scale ..).trans
  rw [norm_neg,norm_div,norm_one,Complex.norm_ofNat]
  have a : mass (convolve (squareSeries-u) squareSeries) ≤ 1/10^9 * 932000 :=
    (mass_convolve ..).trans (mul_le_mul h.first_cost sq_cost (mass_nonneg _) (by norm_num))
  have b : mass (convolve (squareSeries-u) u) ≤ 1/10^9 * 933000 :=
    (mass_convolve ..).trans (mul_le_mul h.first_cost h.witness_cost (mass_nonneg _) (by norm_num))
  exact (mul_le_mul_of_nonneg_left ((mass_add ..).trans (add_le_add a b))
    (by norm_num : (0:ℝ)≤1/2)).trans (by norm_num)

theorem primitive_cost (h : QuadraticTest u q m r) :
    mass (primitive stressSeries-q) ≤ 2/1000 := by
  rw [←primitive_cancel stressSeries q m h.mBox h.qZero]
  apply (mass_primitive _).trans
  have e : stressSeries-m-dx q =
      (stressSeries-stressAt u)+(stressAt u-m-dx q) := by abel
  rw [e]
  exact (mass_add ..).trans ((add_le_add h.stress_cost h.second_cost).trans (by norm_num))

theorem forcing_cost (h : QuadraticTest u q m r) :
    mass (residualSeries-forcingAt u q) ≤ 2 := by
  have e : residualSeries-forcingAt u q =
      convolve slopeSeries (primitive stressSeries-q)
      - scale (5/2) (convolve (squareSeries-u) secondSeries) := by
    rw [convolve_right_sub,convolve_left_sub,scale_sub]
    unfold residualSeries forcingSeries forcingAt
    abel
  rw [e]
  apply (mass_sub ..).trans
  have a : mass (convolve slopeSeries (primitive stressSeries-q)) ≤ 965 * (2/1000) :=
    (mass_convolve ..).trans (mul_le_mul kernel_table.slope h.primitive_cost
      (mass_nonneg _) (by norm_num))
  have b : mass (convolve (squareSeries-u) secondSeries) ≤ 1/10^9*185000 :=
    (mass_convolve ..).trans (mul_le_mul h.first_cost kernel_table.second
      (mass_nonneg _) (by norm_num))
  apply (add_le_add a ((mass_scale ..).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg _)))).trans
  norm_num

theorem residual_mass (h : QuadraticTest u q m r) : mass residualSeries ≤ 45 := by
  have e : residualSeries = (residualSeries-forcingAt u q) + (forcingAt u q-r) + r := by abel
  rw [e]
  exact (mass_add ..).trans ((add_le_add ((mass_add ..).trans (add_le_add h.forcing_cost
    h.third_cost)) h.residual).trans (by norm_num))

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.QuadraticTest
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.QuadraticTest.residual_mass

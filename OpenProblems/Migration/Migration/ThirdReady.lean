import Migration.ThirdShape

/-! A height bound for the complete forcing residual. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
set_option maxHeartbeats 1200000

theorem fourth_box : Box 10 3697 fourthSeries := by
  have v : Box 10 3697 slopeSeries := archive_box.twist_closed _
  have w : Box 10 3697 secondSeries := v.twist_closed _
  exact (w.twist_closed _).twist_closed _

theorem native_rate_bound : mass archiveRateSeries ≤ 100000000000 := by
  have h := rate_bound
  rw [time_eq] at h
  have e : scale ((2:ℂ)^58)⁻¹ (scale (2^58) archiveRateSeries)=archiveRateSeries := by
    rw [scale_scale,inv_mul_cancel₀ (by norm_num),scale_one]
  rw [←e]
  apply (mass_scale ..).trans
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  norm_num

theorem third_height : 2*(mass thirdTest)^2<2^320 := by
  have v : mass (convolve slopeSeries approxPrim)≤965*100000000 :=
    (mass_convolve ..).trans (mul_le_mul kernel_table.slope q_cap
      (mass_nonneg _) (by positivity))
  have w : mass (convolve approxSquare secondSeries)≤268000*185000 :=
    (mass_convolve ..).trans (mul_le_mul sq_cap kernel_table.second
      (mass_nonneg _) (by positivity))
  have x : mass (scale (5/2) (convolve approxSquare secondSeries))≤
      (5/2)*(268000*185000) := by
    apply (mass_scale ..).trans
    rw [norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left w (by norm_num)
  have a : mass (forcingAt approxSquare approxPrim-approxResidual) ≤ 10^12 := by
    apply (mass_sub ..).trans
    apply (add_le_add ((mass_sub ..).trans (add_le_add ((mass_sub ..).trans
      (add_le_add ((mass_sub ..).trans (add_le_add v x)) kernel_table.fourth))
      native_rate_bound)) residual_cost).trans
    norm_num
  have b : mass thirdTest ≤ 2^117*10^12 := by
    rw [thirdTest_eq]
    apply (mass_scale ..).trans
    rw [norm_pow,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left a (by positivity)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg _) b 2)
    (by norm_num : (0:ℝ)≤2)).trans_lt (by
      rw [show (2:ℝ)^320 = (2^160)^2 from pow_mul 2 160 2]
      norm_num)

theorem third_ready : Ready thirdTest := by
  have v : SelfConj vRows ∧ IntegerRows vRows := series_valid vMode angle
  have w : SelfConj wRows ∧ IntegerRows wRows := series_valid wMode angle
  have u : SelfConj uRows ∧ IntegerRows uRows := series_valid uMode listU
  have q : SelfConj qRows ∧ IntegerRows qRows := series_valid qMode listQ
  have r : SelfConj rRows ∧ IntegerRows rRows := series_valid rMode listR
  have t : SelfConj timeRows ∧ IntegerRows timeRows := rate_valid angle
  have f : SelfConj fRows ∧ IntegerRows fRows := series_valid fMode angle
  have e : (2:ℂ)^59=↑((2:ℤ)^59) := by norm_num
  have a : (2:ℂ)=↑(2:ℤ) := by norm_num
  have b : (5:ℂ)=↑(5:ℤ) := by norm_num
  have F : Box 10 5400 fRows := by
    rw [fRows_eq]
    exact (fourth_box.twist_closed _).mono le_rfl (by norm_num)
  have T : Box 10 5400 timeRows := by
    rw [time_eq]
    exact (archive_rate_box.twist_closed _).mono le_rfl (by norm_num)
  have R : Box 10 5400 rRows := by
    rw [rRows_eq]
    exact (checkedR.box 20).twist_closed _
  refine ⟨?_,?_,?_,third_height⟩
  · exact (((((vRows_box.product qRows_box).twist_closed _).sub
      ((uRows_box.product wRows_box).twist_closed _)).sub
      ((F.twist_closed _).mono (by norm_num) (by norm_num))).sub
      ((T.twist_closed _).mono (by norm_num) (by norm_num))).sub
      ((R.twist_closed _).mono (by norm_num) (by norm_num))
  · rw [thirdTest,e,a,b]
    exact (((((v.2.product q.2).scale_int _).sub ((u.2.product w.2).scale_int _)).sub
      (f.2.scale_int _)).sub (t.2.scale_int _)).sub (r.2.scale_int _)
  · rw [thirdTest,e,a,b]
    exact (((((v.1.product q.1).scale_int _).sub ((u.1.product w.1).scale_int _)).sub
      (f.1.scale_int _)).sub (t.1.scale_int _)).sub (r.1.scale_int _)

theorem third_of_digits (v : ℤ→ℤ)
    (hv : ∀ j∈Finset.Icc (-20:ℤ) 20, RowCheck thirdTest j (v j))
    (cap : (∑ j∈Finset.Icc (-20:ℤ) 20, v j) * 10^6 ≤ (2^117)^2) : thirdEnergy :=
  third_ready.scaled v hv thirdTest_eq cap

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.third_of_digits

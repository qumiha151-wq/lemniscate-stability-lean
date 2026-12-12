import Migration.SecondShape

/-! A numerical height bound for the stress witness before digit extraction. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
set_option maxHeartbeats 1200000

theorem mass_deriv {J N : ℤ} {p : Series} (h : Box J N p) :
    mass (dx p) ≤ (N:ℝ)*mass p := by
  have sub : (dx p).support ⊆ p.support := by
    intro k
    contrapose!
    simp only [Finsupp.notMem_support_iff,dx,twist_apply]
    intro e
    simp [e]
  rw [mass,Finsupp.sum_of_support_subset _ sub _ (by simp),mass,Finsupp.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [dx,twist_apply,norm_mul,norm_mul,Complex.norm_I,one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Complex.norm_intCast]
  exact_mod_cast (h _ hk).2

theorem sq_cap : mass approxSquare ≤ 268000 :=
  (checkedU.bound 53).trans (by norm_num)

theorem q_cap : mass approxPrim ≤ 100000000 :=
  (checkedQ.bound 41).trans (by norm_num)

theorem m_cap : mass approxMean ≤ 20000000 :=
  (checkedM.bound 41).trans (by norm_num)

theorem stress_cap : mass (stressAt approxSquare) ≤ 80000000000 := by
  have a : mass (convolve secondSeries secondSeries) ≤ 185000*185000 :=
    (mass_convolve ..).trans (mul_le_mul kernel_table.second kernel_table.second
      (mass_nonneg _) (by norm_num))
  have b : mass (convolve approxSquare approxSquare) ≤ 268000*268000 :=
    (mass_convolve ..).trans (mul_le_mul sq_cap sq_cap (mass_nonneg _) (by norm_num))
  apply (mass_sub ..).trans
  apply (add_le_add a ((mass_scale ..).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _)))).trans
  norm_num

theorem second_height : 2*(mass secondTest)^2<2^320 := by
  have b : Box 10 5400 approxPrim := checkedQ.box 41
  have d : mass (dx approxPrim) ≤ 5400*100000000 := by
    apply (mass_deriv b).trans
    push_cast
    exact mul_le_mul_of_nonneg_left q_cap (by positivity)
  have u : mass (stressAt approxSquare-approxMean-dx approxPrim) ≤ 10^12 :=
    (mass_sub ..).trans ((add_le_add ((mass_sub ..).trans (add_le_add stress_cap m_cap))
      d).trans (by norm_num))
  have a : mass secondTest ≤ 2^117*10^12 := by
    rw [secondTest_eq]
    apply (mass_scale ..).trans
    rw [norm_pow,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left u (by positivity)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg _) a 2)
    (by norm_num : (0:ℝ)≤2)).trans_lt (by
      rw [show (2:ℝ)^320 = (2^160)^2 from pow_mul 2 160 2]
      norm_num)

theorem second_ready : Ready secondTest := by
  have w : SelfConj wRows ∧ IntegerRows wRows := series_valid wMode _
  have u : SelfConj uRows ∧ IntegerRows uRows := series_valid uMode _
  have m : SelfConj mRows ∧ IntegerRows mRows := series_valid qMode _
  have d : SelfConj dRows ∧ IntegerRows dRows := series_valid dMode _
  have M : Box 10 0 mRows := by
    rw [mRows_eq]
    exact (checkedM.box 41).twist_closed _
  have P : Box 10 5400 dRows := by
    rw [dRows_eq]
    exact ((checkedQ.box 41).twist_closed _).twist_closed _
  have e : (2:ℂ)^59=↑((2:ℤ)^59) := by norm_num
  have f : (2:ℂ)=↑(2:ℤ) := by norm_num
  refine ⟨?_,?_,?_,second_height⟩
  · exact ((((wRows_box.product wRows_box).twist_closed _).sub
      (uRows_box.product uRows_box)).sub ((M.twist_closed _).mono
        (by norm_num) (by norm_num))).sub ((P.twist_closed _).mono
        (by norm_num) (by norm_num))
  · rw [secondTest,e,f]
    exact ((((w.2.product w.2).scale_int _).sub (u.2.product u.2)).sub
      (m.2.scale_int _)).sub (d.2.scale_int _)
  · rw [secondTest,e,f]
    exact ((((w.1.product w.1).scale_int _).sub (u.1.product u.1)).sub
      (m.1.scale_int _)).sub (d.1.scale_int _)

theorem second_of_digits (v : ℤ→ℤ)
    (hv : ∀ j∈Finset.Icc (-20:ℤ) 20, RowCheck secondTest j (v j))
    (cap : (∑ j∈Finset.Icc (-20:ℤ) 20, v j) * 10^12 ≤ (2^117)^2) : secondEnergy :=
  second_ready.scaled v hv secondTest_eq cap

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.second_of_digits

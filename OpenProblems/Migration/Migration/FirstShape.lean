import Migration.EnergyInput
import Migration.EnergyRowsTotal

/-! The archived slope square and the first proposed witness fit the
integer row-energy test at 320 bits per signed coefficient. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 1200000

def vMode (a : Raw) : Code :=
  let c : ℤ := if a.time=0 then 2 else 1
  (c*rise a,c*run a)

def uMode (a : Raw) : Code :=
  let c : ℤ := if a.time=0 then 32 else 16
  (c*a.re,c*a.im)

def vRows : Series := series vMode angle
def uRows : Series := series uMode listU

private theorem v_point (a : Raw) : (↑((2:ℝ)^58):ℂ) * jet 1 a = signed vMode a := by
  by_cases h : a.time=0 <;>
    simp [signed,vMode,complex,gauss,jet,rise,KernelMoments.run,h] <;>
      linear_combination ((2:ℂ)*a.space*a.im)*Complex.I_sq

private theorem u_point (a : Raw) :
    (↑((2:ℝ)^58):ℂ) * amplitude 53 a = signed uMode a := by
  by_cases h : a.time=0 <;>
    simp [signed,uMode,complex,gauss,amplitude,laneValue,squareLane,h] <;> ring

theorem vRows_eq : vRows=scale (2^58) slopeSeries := by
  have h := scale_row ((2:ℝ)^58) (jet 1) vMode v_point angle
  push_cast at h
  rw [slope_eq,h]
  rfl

theorem uRows_eq : uRows=scale (2^58) approxSquare := by
  have h := scale_row ((2:ℝ)^58) (amplitude 53) uMode u_point listU
  push_cast at h
  exact h.symm

theorem vRows_box : Box 10 5400 vRows := by
  rw [vRows_eq]
  have h : Box 10 3697 slopeSeries := archive_box.twist_closed _
  exact (h.twist_closed _).mono le_rfl (by norm_num)

theorem uRows_box : Box 10 5400 uRows := by
  rw [uRows_eq]
  have h : Box 10 5400 approxSquare := checkedU.box 53
  exact h.twist_closed _

def firstTest := convolve vRows vRows - scale (2^58) uRows

private theorem scaled_square (p q : Series) :
    convolve (scale (2^58) p) (scale (2^58) p)-scale (2^58) (scale (2^58) q) =
      scale (2^116) (convolve p p-q) := by
  rw [scale_product,scale_sub]
  apply Finsupp.ext
  intro k
  simp only [Finsupp.sub_apply,scale,twist_apply]
  ring

theorem firstTest_eq : firstTest = scale (2^116) (squareSeries-approxSquare) := by
  rw [firstTest,vRows_eq,uRows_eq]
  exact scaled_square _ _

theorem first_height : 2*(mass firstTest)^2 < 2^320 := by
  have v : mass vRows ≤ 2^58*965 := by
    rw [vRows_eq]
    apply (mass_scale ..).trans
    rw [norm_pow,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left kernel_table.slope (by positivity)
  have u : mass uRows ≤ 2^58*268000 := by
    rw [uRows_eq]
    apply (mass_scale ..).trans
    rw [norm_pow,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((checkedU.bound 53).trans (by norm_num)) (by positivity)
  have w : mass (scale (2^58) uRows) ≤ 2^58*(2^58*268000) := by
    apply (mass_scale ..).trans
    rw [norm_pow,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left u (by positivity)
  have a : mass firstTest ≤ (2^58*965)*(2^58*965)+2^58*(2^58*268000) :=
    (mass_sub ..).trans (add_le_add ((mass_convolve ..).trans
      (mul_le_mul v v (mass_nonneg _) (by positivity))) w)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg _) a 2)
    (by norm_num : (0:ℝ)≤2)).trans_lt (by
      rw [show (2:ℝ)^320 = (2^160)^2 from pow_mul 2 160 2]
      norm_num)

theorem first_ready : Ready firstTest := by
  have v : SelfConj vRows ∧ IntegerRows vRows := series_valid vMode angle
  have u : SelfConj uRows ∧ IntegerRows uRows := series_valid uMode listU
  have z : scale (2^58) uRows = scale ((↑((2:ℤ)^58)):ℂ) uRows := by norm_num
  refine ⟨?_,?_,?_,first_height⟩
  · exact (vRows_box.product vRows_box).sub
      ((uRows_box.twist_closed _).mono (by norm_num) (by norm_num))
  · rw [firstTest,z]
    exact (v.2.product v.2).sub (u.2.scale_int _)
  · rw [firstTest,z]
    exact (v.1.product v.1).sub (u.1.scale_int _)

theorem first_of_digits (v : ℤ→ℤ)
    (hv : ∀ j∈Finset.Icc (-20:ℤ) 20, RowCheck firstTest j (v j))
    (cap : (∑ j∈Finset.Icc (-20:ℤ) 20, v j) * 10^24 ≤ (2^116)^2) : firstEnergy :=
  first_ready.scaled v hv firstTest_eq cap

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.first_of_digits

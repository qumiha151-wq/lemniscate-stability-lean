import Migration.MomentDerivativeRows

/-! Conversion of the integer scan to estimates per real Fourier pair. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
open MigrationGeometry.RestartDuhamel Laurent
set_option maxHeartbeats 1200000

theorem gauss_bound (x y : ℤ) : 2*‖gauss x y‖ ≤ (cost2 x y:ℝ) := by
  have l : min x.natAbs y.natAbs ≤ 2*(x.natAbs+y.natAbs) := by omega
  have e : (gauss x y).re = (x:ℝ) := by simp [gauss]
  have d : (gauss x y).im = (y:ℝ) := by simp [gauss]
  apply (mul_le_mul_of_nonneg_left (norm_le_cost _) (by norm_num : (0:ℝ)≤2)).trans_eq
  rw [cost,e,d,cost2,Nat.cast_sub l,Nat.cast_min]
  push_cast
  simp only [Nat.cast_natAbs,Int.cast_abs]
  ring

theorem gauss_norm (x y : ℤ) : ‖gauss x y‖^2 = ((x.natAbs^2+y.natAbs^2:ℕ):ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [gauss,Nat.cast_natAbs,Int.cast_abs,pow_two]

theorem jet_norm (k : ℕ) (a : Raw) :
    ‖jet k a‖ = (a.space:ℝ)^k*‖gauss a.re a.im‖/2^57 := by
  simp [jet,norm_pow]

theorem jet_bound (k : ℕ) (a : Raw) :
    2*‖jet k a‖ ≤ ((a.space^k*cost2 a.re a.im:ℕ):ℝ)/2^57 := by
  rw [jet_norm,Nat.cast_mul,Nat.cast_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gauss_bound ..) (by positivity)

theorem jet_zero {k : ℕ} (hk : k ≠ 0) (a : Raw) (e : a.space=0) :
    jet k a = 0 := by simp [jet,e,zero_pow hk]

theorem norm_v (a : Raw) : 2*‖jet 1 a‖ ≤ ((countOne a).v:ℝ)/2^57 := by
  simpa only [pow_one,countOne] using jet_bound 1 a

theorem norm_w (a : Raw) : 2*‖jet 2 a‖ ≤ ((countOne a).w:ℝ)/2^57 := jet_bound 2 a
theorem norm_j (a : Raw) : 2*‖jet 3 a‖ ≤ ((countOne a).j:ℝ)/2^57 := jet_bound 3 a
theorem norm_f (a : Raw) : 2*‖jet 4 a‖ ≤ ((countOne a).f:ℝ)/2^57 := jet_bound 4 a

theorem norm_tail (a : Raw) : 2*‖rest a‖ ≤ ((countOne a).wt:ℝ)/2^57 := by
  by_cases e : a.time=0
  · simp [rest,e,countOne]
  · simpa only [rest,if_neg e,countOne] using norm_w a

theorem norm_fixed (a : Raw) :
    squareMass (cell a (stat a)) ≤ ((countOne a).w0:ℝ)/(2^57)^2 := by
  by_cases e : a.time=0
  · by_cases n : a.space=0
    · simp [stat,e,cell_zero,squareMass,countOne,n,jet]
    rw [stat,if_pos e,cell,if_pos e,pair_energy _ n,jet_norm,div_pow,mul_pow,gauss_norm]
    simp only [countOne,if_pos e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · simp [stat,e,cell_zero,squareMass,countOne]

theorem short_zero (a : Raw) (n : a.space=0) : short a=0 := by
  simp [short,pr,pi,rise,run,n,gauss]
  norm_num [nearest]

theorem norm_short (a : Raw) : 2*‖short a‖ ≤ ((countOne a).p:ℝ)/4096 := by
  by_cases e : active a
  · have ee : (countOne a).p = cost2 (pr a) (pi a) := by simp only [countOne,e,if_true]
    rw [ee,short,norm_div,←mul_div_assoc]
    have d : ‖(4096:ℂ)‖ = 4096 := by norm_num
    rw [d]
    exact div_le_div_of_nonneg_right (gauss_bound ..) (by norm_num)
  · simp [short,pr,pi,e,gauss,countOne]

theorem jet_slope (a : Raw) : jet 1 a = gauss (rise a) (run a) / 2^57 := by
  unfold jet gauss rise run
  push_cast
  linear_combination ((a.space:ℂ)*a.im/2^57)*Complex.I_sq

theorem norm_gap (a : Raw) : 2*‖gap a‖ ≤ ((countOne a).gap:ℝ)/2^57 := by
  by_cases e : active a
  · have eqn : gap a = gauss (rise a - 2^45*pr a) (run a - 2^45*pi a)/2^57 := by
      rw [gap,jet_slope,short]
      unfold gauss
      push_cast
      ring
    rw [eqn,norm_div,←mul_div_assoc,norm_pow]
    have d : ‖(2:ℂ)‖=2 := by norm_num
    rw [d]
    simp only [countOne,e,if_true]
    exact div_le_div_of_nonneg_right (gauss_bound ..) (by norm_num)
  · simpa [gap,short,pr,pi,e,gauss,countOne] using norm_v a

end MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.norm_gap
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.KernelMoments.norm_fixed

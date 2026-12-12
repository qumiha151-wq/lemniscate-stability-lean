import Migration.RateModes
import Migration.RateFees

/-! Total mass of the scaled native clock derivative. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 1200000

def weightedRate (l : List Raw) := (l.map rateTermArray).sum
def timeRows := weightedRate angle

theorem weighted_eq (l : List Raw) :
    weightedRate l = scale 2 ((l.map fun a => convolve (rateHarmonic a.time) (spatialPair a)).sum) := by
  have cov (p q : Series) : convolve p (scale 2 q)=scale 2 (convolve p q) := by
    simpa only [scale_one,one_mul] using scale_product p q 1 2
  induction l with
  | nil => simp [weightedRate,scale,twist]
  | cons a l ih =>
    have sc (p q : Series) : scale 2 (p+q)=scale 2 p+scale 2 q := twist_add _ _ _
    unfold weightedRate at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,sc,ih,rateTermArray,
      ←scaled_spatial,cov]

theorem time_eq : timeRows = scale (2^58) archiveRateSeries := by
  rw [timeRows,weighted_eq,archiveRateSeries,joint,scale_scale]
  norm_num

theorem spatial_cost (a : Raw) :
    mass (pair 0 a.space (complex (angleMode a))) ≤ 2*(cost2 a.re a.im:ℝ) := by
  have h : mass (pair 0 a.space (complex (angleMode a))) ≤ 2*‖complex (angleMode a)‖ := by
    apply (mass_add ..).trans
    rw [mass_single,mass_single,Complex.norm_conj,two_mul]
  apply h.trans
  by_cases n : a.space=0
  · have k : 2*a.re.natAbs ≤ 2*cost2 a.re a.im := by unfold cost2; omega
    simpa [angleMode,n,complex,gauss,Nat.cast_natAbs] using
      (show (2:ℝ)*a.re.natAbs≤ 2*↑(cost2 a.re a.im) by exact_mod_cast k)
  · have e : complex (angleMode a)=2*gauss a.re a.im := by simp [complex,angleMode,n,gauss]; ring
    rw [e,norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (gauss_bound ..) (by norm_num)

theorem entry_rate_cost (a : Raw) : mass (rateTermArray a) ≤ 2^45*(price a:ℝ) := by
  by_cases h : a.time=0
  · simp [rateTermArray,h,rateHarmonic,convolve,mass,price]
  · apply (mass_convolve ..).trans
    apply (mul_le_mul (clock_cost _) (spatial_cost a) (mass_nonneg _) (by positivity)).trans_eq
    rw [price,if_neg h]
    push_cast
    ring

theorem list_rate_cost (l : List Raw) : mass (weightedRate l) ≤ 2^45*(rateFee l:ℝ) := by
  induction l with
  | nil => simp [weightedRate,mass,rateFee]
  | cons a l ih =>
    have e : rateFee (a::l)=price a+rateFee l := rfl
    change mass (rateTermArray a+weightedRate l) ≤ _
    rw [e,Nat.cast_add,mul_add]
    exact (mass_add ..).trans (add_le_add (entry_rate_cost a) ih)

theorem rate_bound : mass timeRows ≤ 2^58*100000000000 := by
  exact (list_rate_cost angle).trans (by rw [feeTotal]; norm_num)

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.rate_bound

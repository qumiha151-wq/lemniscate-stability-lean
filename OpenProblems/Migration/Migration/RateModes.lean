import Migration.RateClock
import Migration.EnergyColumnPack

/-! Constant-in-space temporal weights evaluated at every archive row. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
set_option maxHeartbeats 1200000

def clockCode : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, j => if j=0 then 2^44 else 0
  | k+2, j =>
    2^44*((if ((k+1:ℕ):ℤ)=j then 1 else 0)+(if -((k+1:ℕ):ℤ)=j then 1 else 0)) +
      (clockCode (k+1) (j-1) + clockCode (k+1) (j-(-1))) - clockCode k j

private theorem pack_at (t : ℤ) (p : Series) (j : ℤ) :
    pack (convolve (Finsupp.single (t,0) 1) p) j 0 320=pack p (j-t) 0 320 := by
  rw [pack_eq,convolve_single,Finsupp.sum_sum_index (by simp) (by simp [add_mul]),pack_eq]
  apply Finsupp.sum_congr
  intro a _
  rw [Finsupp.sum_single_index (by simp),one_mul]
  have e : t+a.1=j ↔ a.1=j-t := by omega
  simp only [weight,Prod.fst_add,Prod.snd_add,exponent,zero_add,e]

theorem pack_clock (k : ℕ) (j : ℤ) :
    pack (rateHarmonic k) j 0 320=(clockCode k j:ℂ) := by
  induction k using Nat.twoStepInduction generalizing j with
  | zero => simp [clockCode,rateHarmonic,pack]
  | one =>
    rw [clock_first,pack_single]
    by_cases h : j=0
    · norm_num [exponent,weight,clockCode,h]
    · simp [weight,clockCode,h,Ne.symm h]
  | more k a b =>
    rw [clock_more,pack_sub,pack_add,pack_scale,clockTwin,pack_add,pack_single,pack_single,
      clockTwin,convolve_left_add,pack_add,pack_at,pack_at,a,b,b,clockCode]
    norm_num [weight,exponent]

def angleMode (a : Raw) : Code :=
  if a.space=0 then (a.re,0) else (2*a.re,2*a.im)

def rateTermArray (a : Raw) := convolve (rateHarmonic a.time)
  (pair 0 a.space (complex (angleMode a)))

theorem scaled_spatial (a : Raw) :
    scale 2 (spatialPair a) = pair 0 a.space (complex (angleMode a)) := by
  by_cases h : a.space=0
  · simp [spatialPair,pair,scale,h,twist_single,angleMode,complex,gauss,←Finsupp.single_add,
      two_mul]
  · simp only [spatialPair,if_neg h,pair,scale,twist_single,twist_add,angleMode,complex,gauss]
    simp only [map_add,map_mul,map_ofNat,map_intCast,Complex.conj_I,Int.cast_mul,Int.cast_ofNat]
    congr 2 <;> ring

theorem rate_term_pack (a : Raw) (h : a.space≤5400) (j : ℤ) :
    pack (rateTermArray a) j 5400 320=
      (clockCode a.time j:ℂ) * complex (col angleMode a) := by
  have bp : Box 0 (↑(5400:ℕ)) (pair 0 a.space (complex (angleMode a))) := by
    have x : |(a.space:ℤ)|≤↑(5400:ℕ) := by simpa using h
    exact (Box.single (by simp) x _).add (Box.single (by simp) (by rw [abs_neg]; exact x) _)
  have z : Box a.time (↑(0:ℕ)) (rateHarmonic a.time) := by
    simpa only [Nat.cast_zero] using clock_rate_box a.time
  rw [rateTermArray,convolve_comm,show (5400:ℕ)=5400+0 from rfl,pack_product bp z]
  simp only [neg_zero,Finset.Icc_self,Finset.sum_singleton,sub_zero,pack_clock,pair_column _ _ h,
    if_true,mul_comm]

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.rate_term_pack

import Migration.SecondReady
import Migration.RateBudget

/-! The third comparison includes the differentiated clock and the
fourth spatial derivative. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.QuadraticWords
set_option maxHeartbeats 1200000

def fMode (a : Raw) : Code :=
  let c : ℤ := (if a.time=0 then 2 else 1)*(a.space:ℤ)^4
  (c*a.re,c*a.im)

def rMode (a : Raw) : Code :=
  let c : ℤ := if a.time=0 then 2^38 else 2^37
  (c*a.re,c*a.im)

def fRows := series fMode angle
def rRows := series rMode listR

private theorem f_point (a : Raw) : (↑((2:ℝ)^58):ℂ) * jet 4 a = signed fMode a := by
  have e : Complex.I^4=1 := by rw [show 4=2*2 from rfl,pow_mul,Complex.I_sq]; norm_num
  by_cases h : a.time=0 <;> simp [signed,fMode,complex,gauss,jet,mul_pow,e,h] <;> ring

private theorem r_point (a : Raw) : (↑((2:ℝ)^58):ℂ) * amplitude 20 a = signed rMode a := by
  by_cases h : a.time=0 <;>
    simp [signed,rMode,complex,gauss,amplitude,laneValue,squareLane,h] <;> ring

theorem fRows_eq : fRows=scale (2^58) fourthSeries := by
  have h := scale_row ((2:ℝ)^58) (jet 4) fMode f_point angle
  push_cast at h
  rw [fourth_eq,h]
  rfl

theorem rRows_eq : rRows=scale (2^58) approxResidual := by
  have h := scale_row ((2:ℝ)^58) (amplitude 20) rMode r_point listR
  push_cast at h
  exact h.symm

theorem qRows_box : Box 10 5400 qRows := by
  rw [qRows_eq]
  exact (checkedQ.box 41).twist_closed _

theorem rate_valid (l : List Raw) : SelfConj (weightedRate l) ∧ IntegerRows (weightedRate l) := by
  induction l with
  | nil =>
    change SelfConj 0 ∧ IntegerRows 0
    exact ⟨by simp [SelfConj],fun _ => Integral.zero⟩
  | cons a l ih =>
    have v := series_valid angleMode [{a with time:=0}]
    have e : series angleMode [{a with time:=0}]=pair 0 a.space (complex (angleMode a)) := by
      simp [series,row,cell,signed,angleMode]
    rw [e] at v
    have c := clock_valid a.time
    change SelfConj (rateTermArray a+weightedRate l) ∧ IntegerRows (rateTermArray a+weightedRate l)
    exact ⟨(c.1.product v.1).add ih.1,(c.2.product v.2).add ih.2⟩

def thirdTest := scale 2 (convolve vRows qRows) - scale 5 (convolve uRows wRows) -
    scale (2^59) fRows - scale (2^59) timeRows - scale (2^59) rRows

private theorem scale_forcing (v q u w f t r : Series) :
    scale 2 (convolve (scale (2^58) v) (scale (2^58) q)) -
    scale 5 (convolve (scale (2^58) u) (scale (2^58) w)) -
    scale (2^59) (scale (2^58) f) - scale (2^59) (scale (2^58) t) - scale (2^59) (scale (2^58) r) =
    scale (2^117) (convolve v q - scale (5/2) (convolve u w)-f-t-r) := by
  rw [scale_product,scale_product]
  apply Finsupp.ext
  intro k
  simp only [Finsupp.sub_apply,scale,twist_apply]
  ring

theorem thirdTest_eq :
    thirdTest=scale (2^117) (forcingAt approxSquare approxPrim-approxResidual) := by
  rw [thirdTest,vRows_eq,qRows_eq,uRows_eq,wRows_eq,fRows_eq,time_eq,rRows_eq]
  exact scale_forcing _ _ _ _ _ _ _

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.thirdTest_eq

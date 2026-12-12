import Migration.FirstShape

/-! The second residual comparison in integer coordinates, using
the same radix and the differentiated primitive witness. -/

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
open MigrationGeometry.RestartDuhamel Laurent EnergyDigit KernelMoments QuadraticWords
open MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000
open MigrationGeometry.NormalJacobi.Rounding.Input.EarlySquare.Slab000
set_option maxHeartbeats 1200000

def wMode (a : Raw) : Code :=
  let c : ℤ := (if a.time=0 then -2 else -1)*(a.space:ℤ)^2
  (c*a.re,c*a.im)

def qMode (a : Raw) : Code :=
  let c : ℤ := if a.time=0 then 131072 else 65536
  (c*a.re,c*a.im)

def dMode (a : Raw) : Code :=
  let c : ℤ := if a.time=0 then 131072 else 65536
  (c*rise a,c*KernelMoments.run a)

def wRows := series wMode angle
def mRows := series qMode listM
def qRows := series qMode listQ
def dRows := series dMode listQ

private theorem w_point (a : Raw) : (↑((2:ℝ)^58):ℂ) * jet 2 a = signed wMode a := by
  by_cases h : a.time=0 <;>
    simp [signed,wMode,complex,gauss,jet,mul_pow,Complex.I_sq,h] <;> ring

private theorem q_point (a : Raw) : (↑((2:ℝ)^58):ℂ) * amplitude 41 a = signed qMode a := by
  by_cases h : a.time=0 <;>
    simp [signed,qMode,complex,gauss,amplitude,laneValue,squareLane,h] <;> ring

private theorem d_point (a : Raw) :
    Complex.I*(a.space:ℂ)*signed qMode a=signed dMode a := by
  by_cases h : a.time=0 <;>
    simp [signed,qMode,dMode,complex,gauss,rise,KernelMoments.run,h]
  · linear_combination (131072:ℂ)*a.space*a.im*Complex.I_sq
  · linear_combination (131072:ℂ)*a.space*a.im*Complex.I_sq

theorem wRows_eq : wRows=scale (2^58) secondSeries := by
  have h := scale_row ((2:ℝ)^58) (jet 2) wMode w_point angle
  push_cast at h
  rw [second_eq,h]
  rfl

theorem mRows_eq : mRows=scale (2^58) approxMean := by
  have h := scale_row ((2:ℝ)^58) (amplitude 41) qMode q_point listM
  push_cast at h
  exact h.symm

theorem qRows_eq : qRows=scale (2^58) approxPrim := by
  have h := scale_row ((2:ℝ)^58) (amplitude 41) qMode q_point listQ
  push_cast at h
  exact h.symm

private theorem deriv_eq (l : List Raw) :
    dx (series qMode l) = series dMode l := by
  induction l with
  | nil => simp [series,row,dx,twist]
  | cons a l ih =>
    unfold series at *
    have sc (p q : Series) : dx (p+q)=dx p+dx q := twist_add _ _ _
    rw [row_cons,row_cons,sc,ih]
    rw [diff_cell,d_point]

theorem dRows_eq : dRows=scale (2^58) (dx approxPrim) := by
  rw [←dx_scale,←qRows_eq]
  exact (deriv_eq listQ).symm

theorem wRows_box : Box 10 5400 wRows := by
  rw [wRows_eq]
  have v : Box 10 3697 slopeSeries := archive_box.twist_closed _
  have w : Box 10 3697 secondSeries := v.twist_closed _
  exact (w.twist_closed _).mono le_rfl (by norm_num)

def secondTest := scale 2 (convolve wRows wRows)-convolve uRows uRows-
    scale (2^59) mRows-scale (2^59) dRows

private theorem scaled_stress (w u m d : Series) :
    scale 2 (convolve (scale (2^58) w) (scale (2^58) w))-
    convolve (scale (2^58) u) (scale (2^58) u)-
    scale (2^59) (scale (2^58) m)-scale (2^59) (scale (2^58) d) =
    scale (2^117) (convolve w w - scale (1/2) (convolve u u)-m-d) := by
  rw [scale_product,scale_product]
  apply Finsupp.ext
  intro k
  simp only [Finsupp.sub_apply,scale,twist_apply]
  ring

theorem secondTest_eq :
    secondTest=scale (2^117) (stressAt approxSquare-approxMean-dx approxPrim) := by
  rw [secondTest,wRows_eq,uRows_eq,mRows_eq,dRows_eq]
  exact scaled_stress _ _ _ _

end MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.EnergyInput.secondTest_eq

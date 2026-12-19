import SolitonClassification.Limits.FrozenTests

/-! # Normalized loads and the quadratic relation used only at degree two -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Exponential
open Branch

structure Frame where
  x : Test
  y : Test
  a : ℝ
  ap : 0<a
  cap : a≤1
  px : Plain x
  py : Plain y

namespace Frame
variable (d : Frame)

def c := 3*d.a*γ
def E := d.x^2+d.y^2+d.c • (1:Test)

theorem x_sq : d.x^2=d.E-d.y^2-d.c • (1:Test) := by rw [E];abel

theorem c_pos : 0<d.c := by have := d.ap;have := γ_pos;unfold c;positivity
theorem c_le : d.c≤3 := by
  have v := mul_le_mul_of_nonneg_left gamma_lt_one.le d.ap.le
  rw [c];linarith [d.cap]

theorem pE : Plain d.E :=
  ((d.px.power 2).add (d.py.power 2)).add (plain_one.smul _)

def atom (i j k : ℕ) (f : Wave) := d.x^i*d.E^j*d.y^k*lift f

theorem avg_atom (i j k : ℕ) (f : Wave) :
    frozen (d.atom i j k f)=avg f • d.atom i j k 1 := by
  rw [atom,atom,((d.px.power i).mul (d.pE.power j) |>.mul (d.py.power k)).pull,
    frozen_lift,map_one,mul_smul_comm]

theorem centered (T : Reading) (i j k : ℕ) (f : Wave) :
    center T (d.atom i j k f)=T (d.atom i j k (f-avg f • (1:Wave))) := by
  rw [center_apply,d.avg_atom,atom,atom,atom]
  simp only [map_sub,map_smul,mul_sub,mul_smul_comm]

end Frame

end Exponential

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Exponential.Frame.avg_atom
#print axioms ClosedSimilarity.Limits.Exponential.Frame.centered

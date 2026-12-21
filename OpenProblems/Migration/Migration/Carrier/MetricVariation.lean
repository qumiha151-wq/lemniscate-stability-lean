import Migration.Carrier.GraphCurvature

/-! # First and second variations of speed and turning numerator -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {s t r : ℝ}

def metric1 (t s : ℝ) := 2 * (V.along t s * V.aa s + V.across t s * V.u s)
def metric2 (s : ℝ) := 2 * (V.aa s^2 + V.u s^2)
def det1 (t s : ℝ) := k s * V.metric1 t s + V.w s + 2*t*V.det2 s
def detD (s : ℝ) := k s * V.metric2 s + 2*V.det2 s
def speed1 (t s : ℝ) := V.metric1 t s / (2 * V.speed t s)
def speed2 (t s : ℝ) := (V.metric2 s / 2 - V.speed1 t s ^2) / V.speed t s

theorem along_t (t s : ℝ) : HasDerivAt (fun x => V.along x s) (V.aa s) t := by
  apply (((hasDerivAt_id' t).mul_const (k s * V.v s)).const_sub 1).congr_deriv
  rw [aa,one_mul]

theorem across_t (t s : ℝ) : HasDerivAt (fun x => V.across x s) (V.u s) t := by
  exact ((hasDerivAt_id' t).mul_const (V.u s)).congr_deriv (one_mul _)

theorem metric_t (t s : ℝ) : HasDerivAt (fun x => V.metric x s) (V.metric1 t s) t := by
  apply (((V.along_t t s).pow 2).add ((V.across_t t s).pow 2)).congr_deriv
  simp only [metric1,Nat.cast_ofNat]; ring

theorem metric1_t (t s : ℝ) : HasDerivAt (fun x => V.metric1 x s) (V.metric2 s) t := by
  apply ((((V.along_t t s).mul_const _).add ((V.across_t t s).mul_const _)).const_mul 2).congr_deriv
  unfold metric2; ring

theorem det_t (t s : ℝ) : HasDerivAt (fun x => V.det x s) (V.det1 t s) t := by
  apply ((((V.metric_t t s).const_mul (k s)).add ((hasDerivAt_id' t).mul_const _)).add
    (((hasDerivAt_id' t).pow 2).mul_const _)).congr_deriv
  simp only [det1,Nat.cast_ofNat]; ring

theorem det1_t (t s : ℝ) : HasDerivAt (fun x => V.det1 x s) (V.detD s) t := by
  apply ((((V.metric1_t t s).const_mul (k s)).add_const _).add
    (((hasDerivAt_id' t).const_mul 2).mul_const _)).congr_deriv
  unfold detD; ring

theorem speed_t (a : 0 < V.along t s) :
    HasDerivAt (fun x => V.speed x s) (V.speed1 t s) t :=
  (V.metric_t t s).sqrt (V.metric_pos a).ne'

theorem speed1_t (a : 0 < V.along t s) :
    HasDerivAt (fun x => V.speed1 x s) (V.speed2 t s) t := by
  have h := V.speed_pos a
  apply ((V.metric1_t t s).div ((V.speed_t a).const_mul 2) (mul_pos two_pos h).ne').congr_deriv
  simp only [speed2,speed1]
  field_simp

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.speed1_t
#print axioms MigrationGeometry.Carrier.Jet.det1_t

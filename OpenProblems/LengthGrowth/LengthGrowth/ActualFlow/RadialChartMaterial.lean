import LengthGrowth.ActualFlow.RadialEndpointContinuation
import LengthGrowth.ActualFlow.RadialMaterialRates

noncomputable section
open Set Filter
open scoped Topology
open scoped ContDiff
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.MaterialPolarChart

variable {J : Set ℝ} (D : SmoothPeriodicImmersion J) {A : ℝ}
    (C : MaterialPolarChart J D.period A D.position)

theorem inverse_orientation {t : ℝ} (ht : t∈J) (y : ℝ) : 0<deriv (C.inverse t) y := by
  have dθ := ((joint_smooth_space_slice C.smooth_angle ht).differentiable (by simp) (C.inverse t y)).hasDerivAt
  have dg := ((joint_smooth_space_slice C.smooth_inverse ht).differentiable (by simp) y).hasDerivAt
  have d := (dθ.comp y dg).deriv
  rw [show C.angle t ∘ C.inverse t=id from funext (C.right_inverse t ht),deriv_id] at d
  have p := C.orientation t ht (C.inverse t y)
  by_contra! low
  nlinarith [mul_nonpos_of_nonneg_of_nonpos p.le low]

def labelMap (ha : 0<A) : Material.LabelMap D where
  period := A
  period_pos := ha
  q := C.inverse
  smooth := C.smooth_inverse
  degreeOne := C.inverse_drift
  positive := fun _ ht=>C.inverse_orientation D ht

theorem polar_length_eq (ha : 0<A) {t : ℝ} (ht : t∈J) :
    materialLength (polarPosition (C.radius t)) A = materialLength (D.position t) D.period := by
  let Q := C.labelMap D ha
  have x : Q.reparam.position t=polarPosition (C.radius t) := funext (C.radial_position t ht)
  rw [←x]
  exact Q.length_eq ht

theorem polar_normal_motion (ha : 0<A) {t:ℝ} (ht:t∈J)
    (flow : ∀u,inner ℝ (D.velocity t u) (normal (D.position t) u) = -force (D.position t) u) (y:ℝ) :
    inner ℝ (deriv (fun s=>polarPosition (C.radius s) y) t) (normal (polarPosition (C.radius t)) y) =
      -force (polarPosition (C.radius t)) y := by
  let Q := C.labelMap D ha
  have x (s) (hs:s∈J) : Q.reparam.position s=polarPosition (C.radius s) := funext (C.radial_position s hs)
  have ev : (fun s=>Q.reparam.position s y)=ᶠ[𝓝 t](fun s=>polarPosition (C.radius s) y) := by
    filter_upwards [D.time_open.mem_nhds ht] with s hs
    exact congrFun (x s hs) y
  have v : Q.reparam.velocity t y=deriv (fun s=>polarPosition (C.radius s) y) t := ev.deriv_eq
  rw [←v,←x t ht]
  exact Q.elastic ht flow y

end LengthGrowth.RadialWiener.MaterialPolarChart
#print axioms LengthGrowth.RadialWiener.MaterialPolarChart.polar_length_eq
#print axioms LengthGrowth.RadialWiener.MaterialPolarChart.polar_normal_motion

import LengthGrowth.ActualFlow.RadialLocalMotion
import LengthGrowth.ActualFlow.ForwardDissipation

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener.Coefficients

def positiveWindow (D:ForwardImmersion) {I:Set ℝ} (io:IsOpen I) (sub:I⊆Ioi 0) :
    SmoothPeriodicImmersion I where
  time_open:=io
  period:=D.period
  period_pos:=D.period_pos
  position:=D.position
  joint_smooth:=D.interior_joint_smooth.mono (fun _ h=>⟨sub h.1,h.2⟩)
  periodic:=fun t ht=>D.periodic t (sub ht).le
  immersion:=fun t ht=>D.immersion t (sub ht).le

theorem material_radius_motion (D:ForwardImmersion) (flow:D.IsNormalFEF) {I:Set ℝ} (io:IsOpen I)
    (sub:I⊆Ioi 0) {m:ℝ} (hm:0<m) (C:MaterialPolarChart I D.period (period*m) D.position)
    (h:ℝ→ℝ→ℝ) (R τ:ℝ→ℝ)
    (rad:∀t∈I,∀y,C.radius t y=R t*(1+h (τ t) (y/m))) {t:ℝ} (ht:t∈I) (y:ℝ) :
    (conj (deriv (fun z=>evolvingPosition R τ (coveredRadius m h) z y) t)*
      normal (evolvingPosition R τ (coveredRadius m h) t) y).re = -force (evolvingPosition R τ (coveredRadius m h) t) y := by
  let E:=positiveWindow D io sub
  have velocity (u) : inner ℝ (E.velocity t u) (normal (E.position t) u) = -force (E.position t) u := by
    have d := (flow t (sub ht) u).deriv
    change inner ℝ (deriv (fun s=>D.position s u) t) (normal (D.position t) u) = -force (D.position t) u
    rw [d,show -(force (D.position t) u:ℂ)*normal (D.position t) u=(-force (D.position t) u) • normal (D.position t) u by simp [Complex.real_smul],
      real_inner_smul_left,real_inner_self_eq_norm_sq,normal_unit (D.immersion _ (sub ht).le)]
    ring
  have trueMotion := C.polar_normal_motion E (mul_pos period_pos hm) ht velocity y
  have slice (w) (hw:w∈I) : polarPosition (C.radius w)=evolvingPosition R τ (coveredRadius m h) w := by
    funext v
    simp only [polarPosition,evolvingPosition,scalePosition,coveredRadius,rad w hw,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
  have agree : (fun s=>polarPosition (C.radius s) y)=ᶠ[𝓝 t](fun s=>evolvingPosition R τ (coveredRadius m h) s y) := by
    filter_upwards [io.mem_nhds ht] with s hs
    exact congrFun (slice s hs) y
  rw [agree.deriv_eq,slice t ht,Complex.inner] at trueMotion
  simpa only [mul_comm] using trueMotion

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.material_radius_motion

import Migration.RestartMaterialPrimitive
import Migration.RestartDuhamelGeometricRate

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.MaterialAngle
open Flow MaterialGauge GeometricRate
variable {J : Set ℝ} (D : SmoothPeriodicImmersion J)

def density (t x : ℝ) := speed (D.position t) x * curvature (D.position t) x

/-- The angle of the base tangent follows its actual temporal angular velocity.
The remaining labels are reached by integrating the signed Frenet curvature. -/
def angle (a q t x : ℝ) :=
  (q + ∫ r in a..t, D.velocityGradientNormal r 0) + ∫ s in 0..x, density D t s

theorem density_smooth : ContDiffOn ℝ ∞ (Function.uncurry (density D)) (J ×ˢ (univ:Set ℝ)) :=
  D.speed_joint_smooth.mul D.curvature_joint_smooth

private theorem timeBase_deriv (conn : OrdConnected J) {a t : ℝ} (ha : a∈J) (ht : t∈J) :
    HasDerivAt (fun r => ∫ y in a..r,D.velocityGradientNormal y 0) (D.velocityGradientNormal t 0) t := by
  have c := (joint_smooth_time_slice D.velocityGradientNormal_joint_smooth 0).continuousOn
  have meas := c.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) D.time_open.measurableSet t
  rw [nhdsWithin_eq_nhds.mpr (D.time_open.mem_nhds ht)] at meas
  exact intervalIntegral.integral_hasDerivAt_right ((c.mono (conn.uIcc_subset ha ht)).intervalIntegrable)
    meas (c.continuousAt (D.time_open.mem_nhds ht))

theorem angle_smooth (conn : OrdConnected J) {a : ℝ} (ha : a∈J) (q : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (angle D a q)) (J ×ˢ (univ:Set ℝ)) := by
  have b : ContDiffOn ℝ ∞ (fun r=>∫ y in a..r,D.velocityGradientNormal y 0) J := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen D.time_open).mpr
    refine ⟨fun t ht=>(timeBase_deriv D conn ha ht).differentiableAt.differentiableWithinAt,?_⟩
    exact (joint_smooth_time_slice D.velocityGradientNormal_joint_smooth 0).congr
      (fun t ht => (timeBase_deriv D conn ha ht).deriv)
  exact (contDiffOn_const.add (b.comp contDiff_fst.contDiffOn (fun z hz=>hz.1))).add
    (spatialPrimitive_smooth D.time_open (density_smooth D))

theorem angle_space (a q : ℝ) {t : ℝ} (ht : t∈J) (x : ℝ) :
    HasDerivAt (angle D a q t) (density D t x) x := by
  have c := (joint_smooth_space_slice (density_smooth D) ht).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add _

theorem angle_time (conn : OrdConnected J) {a t : ℝ} (ha : a∈J) (ht : t∈J) (q x : ℝ) :
    HasDerivAt (fun r=>angle D a q r x) (D.velocityGradientNormal t x) t := by
  have space := hasDerivAt_intervalIntegral_of_jointC1 (a:=0) (b:=x) (F:=density D)
    D.time_open ((density_smooth D).of_le (by simp)) ht
  have idD (s : ℝ) : deriv (fun r=>density D r s) t=deriv (D.velocityGradientNormal t) s := by
    have ds:=joint_smooth_time_hasDerivAt D.time_open (f:=fun t=>speed (D.position t)) D.speed_joint_smooth ht s
    have dk:=joint_smooth_time_hasDerivAt D.time_open (f:=fun t=>curvature (D.position t)) D.curvature_joint_smooth ht s
    change deriv (fun r=>speed (D.position r) s*curvature (D.position r) s) t=_
    exact (ds.mul dk).deriv.trans (by linarith only [D.curvature_metric_time_identity ht s])
  simp_rw [idD] at space
  have sm:=joint_smooth_space_slice D.velocityGradientNormal_joint_smooth ht
  have dc:Continuous (deriv (D.velocityGradientNormal t)) := (contDiff_infty_iff_deriv.mp sm).2.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _=>(sm.differentiable (by simp) y).hasDerivAt) (dc.intervalIntegrable ..)] at space
  exact (((timeBase_deriv D conn ha ht).const_add q).add space).congr_deriv (by ring)

private theorem direction_transport {I : Set ℝ} (conn : OrdConnected I)
    {f : ℝ→ℂ} {b v : ℝ→ℝ} {a t : ℝ} (ha : a∈I) (ht : t∈I)
    (df : ∀r∈I,HasDerivAt f ((v r:ℂ)*(Complex.I*f r)) r)
    (db : ∀r∈I,HasDerivAt b (v r) r)
    (init : f a=direction (b a)) : f t=direction (b t) := by
  let g := fun r=>Complex.exp (-((b r:ℂ)*Complex.I))*f r
  have cancel (r : ℝ) (hr : r∈I) : HasDerivAt g 0 r := by
    have rotate := ((db r hr).ofReal_comp.mul_const Complex.I).neg.cexp
    exact (rotate.mul (df r hr)).congr_deriv (by ring)
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=t)
    (fun r hr => cancel r (conn.uIcc_subset ha ht hr)) (intervalIntegrable_const (c:=(0:ℂ)))
  have eq : g t=g a := sub_eq_zero.mp (by simpa using h.symm)
  change Complex.exp (-((b t:ℂ)*Complex.I))*f t=Complex.exp (-((b a:ℂ)*Complex.I))*f a at eq
  rw [init,direction,←Complex.exp_add,neg_add_cancel,Complex.exp_zero] at eq
  calc
    f t = Complex.exp ((b t:ℂ)*Complex.I)*(Complex.exp (-((b t:ℂ)*Complex.I))*f t) := by
      rw [←mul_assoc,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
    _ = direction (b t) := by rw [eq,mul_one]; rfl

/-- Matching one tangent vector at the launch point supplies the full
space–time lift. This does not require constant speed. -/
theorem angle_lifts (conn : OrdConnected J) {a : ℝ} (ha : a∈J) {q : ℝ}
    (anchor : tangent (D.position a) 0=direction q) {t : ℝ} (ht : t∈J) (x : ℝ) :
    tangent (D.position t) x=direction (angle D a q t x) := by
  have atBase : tangent (D.position t) 0=direction (angle D a q t 0) :=
    direction_transport (f:=fun r=>tangent (D.position r) 0) (b:=fun r=>angle D a q r 0)
      (v:=fun r=>D.velocityGradientNormal r 0) conn ha ht (fun r hr=>D.tangent_time_hasDerivAt hr 0)
      (fun r hr=>angle_time D conn ha hr q 0) (by simpa [angle] using anchor)
  apply direction_transport (I:=univ) ordConnected_univ (mem_univ (0:ℝ)) (mem_univ x)
    (f:=tangent (D.position t)) (b:=angle D a q t) (v:=density D t)
  · exact fun r _=>tangent_hasDerivAt (D.position_slice_smooth ht) (D.immersion t ht) r
  · exact fun r _=>angle_space D a q ht r
  · exact atBase

end MigrationGeometry.RestartDuhamel.MaterialAngle
#print axioms MigrationGeometry.RestartDuhamel.MaterialAngle.angle_lifts

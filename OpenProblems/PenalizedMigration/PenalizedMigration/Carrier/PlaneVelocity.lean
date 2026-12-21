import PenalizedMigration.Carrier.WindingSeam

/-! # Reconstruction and the time derivative of the moving plane curve -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
open MigrationGeometry.RestartDuhamel
open PhysicalModes AngularReality AngleRecovery Charge
namespace Winding
set_option maxHeartbeats 425000
variable {h : ℝ} {hh : 0 < h}
open Parametric GeometricRate
variable {m : ℝ} {θ : ℝ → ℝ → ℝ} {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

namespace Family

open Flow

private theorem pick_open (Y : ℝ → ℝ → ℝ → ℂ)
    (q : ∀ j, PlaneJets h j (fun z t => Y z.1 t z.2)) (a : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (Y a)) (Ioo 0 h ×ˢ (univ : Set ℝ)) := by
  have s := plane_joint (X:=fun z t => Y z.1 t z.2) q
  have r : ContDiff ℝ ∞ (fun z : ℝ × ℝ => ((a,z.2),z.1)) :=
    (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
  exact s.comp r.contDiffOn (fun _ hz => ⟨mem_univ _,hz.1⟩)

private theorem pick_cont (Y : ℝ → ℝ → ℝ → ℂ)
    (q : PlaneJets h 0 (fun z t => Y z.1 t z.2)) (a : ℝ) :
    ContinuousOn (Function.uncurry (Y a)) (Icc 0 h ×ˢ (univ : Set ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let T := Icc 0 h ×ˢ (univ : Set ℝ)
  have k : Continuous (fun z : T => ((a,z.val.2),(⟨z.val.1,z.property.1⟩ : Icc (0:ℝ) h))) :=
    (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)).prodMk
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  exact q.continuous.comp k

private theorem pick_time (F : ComplexFamily) (q : PlaneJets h 0 F) (z : Plane) :
    ContinuousOn (F z) (Icc 0 h) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (q.continuous.comp ((continuous_const (y:=z)).prodMk continuous_id))

variable (p : Family h m θ A M)
include p

theorem slice_derivative (b : ℂ) (r a t x : ℝ) :
    HasDerivAt (Charge.plane b r (A a) (M a) t)
      ((scaleR r (A a) (M a) t:ℂ)*direction (A a t x)) x := by
  have c : Continuous (density (scaleR r (A a) (M a)) (A a) t) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (p.smooth a t).continuous).mul continuous_const))
  exact ((c.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _)

theorem position_open (b : ℂ) (r a : ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (Charge.plane b r (A a) (M a)))
      (Ioo 0 h ×ˢ (univ : Set ℝ)) :=
  pick_open (fun u => Charge.plane b r (A u) (M u)) (fun j => p.plane j b r) a

theorem position_cont (b : ℂ) (r a : ℝ) :
    ContinuousOn (Function.uncurry (Charge.plane b r (A a) (M a)))
      (Icc 0 h ×ˢ (univ : Set ℝ)) :=
  pick_cont (fun u => Charge.plane b r (A u) (M u)) (p.plane 0 b r) a

theorem track_rate (b : ℂ) (r a : ℝ) {t : ℝ} (ht : t∈Ioo 0 h) :
    HasDerivAt (track b r (A a) (M a))
      ((scaleR r (A a) (M a) t:ℂ)*motion (A a t) (M a t) 0) t := by
  have c : ContinuousOn (fun u => (scaleR r (A a) (M a) u:ℂ)*motion (A a u) (M a u) 0) (Icc 0 h) :=
    pick_time (fun z s => (scaleR r (A z.1) (M z.1) s:ℂ)*motion (A z.1 s) (M z.1 s) z.2)
      ((motion_jets (p.jets 0).1 (p.jets 0).2).scale (p.radius 0 r)) (a,0)
  have m := c.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) measurableSet_Icc t
  have nb : Icc 0 h ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  rw [nhdsWithin_eq_nhds.mpr nb] at m
  apply (intervalIntegral.integral_hasDerivAt_right _ m (c.continuousAt nb)).const_add
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1.le]
  exact c.mono (Icc_subset_Icc le_rfl ht.2.le)

theorem plane_rate (b : ℂ) (r a : ℝ) {t : ℝ} (ht : t∈Ioo 0 h) (x : ℝ) :
    HasDerivAt (fun u => Charge.plane b r (A a) (M a) u x)
      ((scaleR r (A a) (M a) t:ℂ)*motion (A a t) (M a t) x) t := by
  let X := Charge.plane b r (A a) (M a)
  let R := scaleR r (A a) (M a)
  let V := fun y => (R t:ℂ)*motion (A a t) (M a t) y
  let U := fun y => deriv (fun u => X u y) t
  have sm := position_open p b r a
  have dz (y : ℝ) : HasDerivAt (U-V) 0 y := by
    obtain ⟨w,dx,dt⟩ := common_mixed_velocity (f:=X) isOpen_Ioo isOpen_univ sm ht (mem_univ y)
    have slope : (fun u => deriv (X u) y) = (fun u => (R u:ℂ)*direction (A a u y)) :=
      funext (fun u => (slice_derivative p b r a u y).deriv)
    rw [slope] at dt
    have dr := p.scale_rate r a ht
    have dm := ((motion_deriv (p.smooth a t) (M a t) y).const_mul (R t:ℂ))
    apply (dx.sub dm).congr_deriv
    rw [dt.unique (dr.ofReal_comp.mul (direction_rate ((p.flow a t ht).1 y)))]
    simp only [R, Complex.ofReal_neg,Complex.ofReal_mul]
    ring
  have zero : U 0 = V 0 := by
    have e : (fun u => X u 0) = track b r (A a) (M a) := by
      funext u
      simp only [X,Charge.plane,positionFromPhase,intervalIntegral.integral_same,add_zero]
    unfold U
    rw [e]
    exact (track_rate p b r a ht).deriv
  have same := is_const_of_deriv_eq_zero (fun y => (dz y).differentiableAt) (fun y => (dz y).deriv) x 0
  rw [Pi.sub_apply,Pi.sub_apply,zero,sub_self,sub_eq_zero] at same
  have c : ContDiffOn ℝ ∞ (fun t => X t x) (Ioo 0 h) :=
    sm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht' => ⟨ht',mem_univ x⟩)
  exact (((c.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt).congr_deriv same

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.slice_derivative
#print axioms MigrationGeometry.Carrier.Winding.Family.plane_rate

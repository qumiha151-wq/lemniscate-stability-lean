import PenalizedMigration.Carrier.PlaneVelocity

/-! # The deficit in position after one period is independent of time -/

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
private theorem section_time {Y : ℝ → ℝ → ℂ}
    (c : ContinuousOn (Function.uncurry Y) (Icc 0 h ×ˢ (univ:Set ℝ)))
    {t : ℝ} (ht : t≤h) (x : ℝ) : ContinuousOn (fun s => Y s x) (Icc 0 t) :=
  c.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hu => ⟨⟨hu.1,hu.2.trans ht⟩,mem_univ _⟩)

variable (p : Family h m θ A M)
include p

theorem plane_at_start (b : ℂ) (r a : ℝ) (x : ℝ) :
    Charge.plane b r (A a) (M a) 0 x = b + ∫ y in (0:ℝ)..x, (r:ℂ)*direction (θ 0 y) := by
  simp only [Charge.plane,positionFromPhase,track,intervalIntegral.integral_same,add_zero,
    density,scale_start,p.start]

theorem same_start {γ : ℝ → ℂ} (r a : ℝ)
    (v : ∀ x, HasDerivAt γ ((r:ℂ)*direction (θ 0 x)) x) :
    Charge.plane (γ 0) r (A a) (M a) 0 = γ := by
  funext x
  rw [plane_at_start p]
  have c : Continuous (fun y => (r:ℂ)*direction (θ 0 y)) := by
    rw [←p.start a]
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (p.smooth a 0).continuous).mul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => v y) (c.intervalIntegrable ..)]
  abel

theorem plane_periodic (i : ∃ n : ℤ, m = (n:ℝ)) (b : ℂ) (r a : ℝ)
    (closed : Function.Periodic (Charge.plane b r (A a) (M a) 0) period)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    Function.Periodic (Charge.plane b r (A a) (M a) t) period := by
  let X := Charge.plane b r (A a) (M a)
  let F := fun s => X s period - X s 0
  have c (x : ℝ) : ContinuousOn (fun s => X s x) (Icc 0 t) :=
    section_time (position_cont p b r a) ht.2 x
  have d (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt F 0 u := by
    have mem : u ∈ Ioo 0 h := ⟨hu.1,hu.2.trans_le ht.2⟩
    apply ((plane_rate p b r a mem period).sub (plane_rate p b r a mem 0)).congr_deriv
    have v := p.motion_periodic i a u (M a u) 0
    rw [zero_add] at v
    rw [v,sub_self]
  have cf : ContinuousOn F (Icc 0 t) := (c period).sub (c 0)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 cf d
    (intervalIntegrable_const (c:=(0:ℂ)))
  have f0 : F 0 = 0 := sub_eq_zero.mpr (by simpa only [zero_add,X] using closed 0)
  rw [intervalIntegral.integral_zero,f0,sub_zero] at eq
  let v := density (scaleR r (A a) (M a)) (A a) t
  have cs : Continuous v :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (p.smooth a t).continuous).mul continuous_const))
  have per : Function.Periodic v period := fun x => by simp only [v,density,p.direction_periodic i a t x]
  have e : (∫ x in 0..period, v x)=0 := by
    simpa only [F,X,Charge.plane,positionFromPhase,intervalIntegral.integral_same,add_zero,add_sub_cancel_left,v]
      using eq.symm
  intro x
  change _ + (∫ u in (0:ℝ)..x+period,v u) = _ + (∫ u in (0:ℝ)..x,v u)
  rw [per.intervalIntegral_add_eq_add 0 x (fun s u => cs.intervalIntegrable s u),zero_add,e,add_zero]

theorem plane_free (b : ℂ) (r : ℝ) {t : ℝ} (ht : t∈Icc 0 h) :
    Charge.plane b r (A 0) (M 0) t = nativeX b r θ t := by
  have eq : track b r (A 0) (M 0) t = movingBase b 0 (radiusFromPhase r θ) θ t := by
    unfold track movingBase
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have m : u∈Icc 0 h := ⟨hu.1,hu.2.trans ht.2⟩
    simp only [p.scale_free r m,(p.free u m).1,(p.free u m).2,motion_free]
  funext x
  simp only [Charge.plane,nativeX,positionFromPhase,eq,density,p.scale_free r ht,(p.free t ht).1]

end Family

end Winding

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Winding.Family.same_start
#print axioms MigrationGeometry.Carrier.Winding.Family.plane_periodic
#print axioms MigrationGeometry.Carrier.Winding.Family.plane_free

import Migration.Carrier.GlobalArgument

/-! # The difference between lifts of opposite chord directions is constant on the strip -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {X : ℝ → ℂ} {x y h : ℝ}
variable {A : ℝ × ℝ → ℝ}

structure Lift (X : ℝ → ℂ) (A : ℝ × ℝ → ℝ) : Prop where
  cont : Continuous A
  angle : ∀ x, ∀ h ∈ cell, (A (x,h) : Angle) = (secant X x h).arg

theorem secant_lift (p : Embedded X) : ∃ A, Lift X A := by
  have c : Continuous (clip (2*π)) := continuous_const.max (continuous_const.min continuous_id)
  have d : Continuous (fun z : ℝ × ℝ => secant X z.1 (clip (2*π) z.2)) :=
    (secant_cont p).comp (continuous_fst.prodMk (c.comp continuous_snd))
  obtain ⟨A,g,e⟩ := real_argument d (fun z => secant_ne p _ (clip_in period_pos _))
  exact ⟨A,g,fun x h j => by simpa only [clip_eq j] using e (x,h)⟩

private theorem cell_conn : PreconnectedSpace cell :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc

theorem Lift.reverse (k : Lift X A) (p : Embedded X) (x y : ℝ) (d : h ∈ cell) :
    A (x+h,2*π-h) - A (x,h) = A (y,2*π) - A (y,0) := by
  let _ := cell_conn
  let f := fun z : ℝ × cell => A (z.1+z.2.val,2*π-z.2.val)
  let g := fun z : ℝ × cell => A (z.1,z.2.val)
  have s : Continuous (fun z : ℝ × cell => z.2.val) := continuous_subtype_val.comp continuous_snd
  have r : Continuous f := k.cont.comp
    ((continuous_fst.add s).prodMk (continuous_const.sub s))
  have e : Continuous g := k.cont.comp (continuous_fst.prodMk s)
  have b : ∀ z, (f z : Angle) - (g z : Angle) = (π : Angle) := by
    rintro ⟨t,⟨l,i⟩⟩
    have m : 2*π-l ∈ cell := ⟨sub_nonneg.mpr i.2,sub_le_self _ i.1⟩
    change (A (t+l,2*π-l) : Angle) - (A (t,l) : Angle) = _
    rw [k.angle _ _ m,k.angle _ _ i,flip p,Complex.arg_neg_coe_angle (secant_ne p _ i),
      add_sub_cancel_left]
  have l := lift_difference r e b (x,⟨h,d⟩) (y,⟨0,left_mem_Icc.mpr period_pos.le⟩)
  simpa only [f,g,sub_zero,add_zero] using l

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.secant_lift
#print axioms MigrationGeometry.Carrier.Degree.Lift.reverse

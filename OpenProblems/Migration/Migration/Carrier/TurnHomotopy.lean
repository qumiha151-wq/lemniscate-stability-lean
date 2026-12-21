import Migration.Carrier.TurningTheorem

/-! # Rotation number is preserved in every regular homotopy, even through self-intersections -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Degree
open Gap Repeat
variable {F : ℝ → ℝ → ℂ} {X Y : ℝ → ℂ} {c x s t T : ℝ} {m n : ℤ}

theorem derivative_periodic (u : Function.Periodic X (2*π)) :
    Function.Periodic (deriv X) (2*π) := by
  intro x
  rw [←deriv_comp_add_const]
  exact congrArg (fun Y : ℝ → ℂ => deriv Y x) (funext u)

theorem homotopy (k : Continuous (fun z : ℝ × ℝ => deriv (F z.1) z.2))
    (q : ∀ t, Function.Periodic (F t) (2*π)) (d : ∀ t x, deriv (F t) x ≠ 0)
    (j : Turns (F s) n) (t : ℝ) : Turns (F t) n := by
  obtain ⟨A,z,l⟩ := real_argument k (fun w => d _ _)
  obtain ⟨_,φ,b,w,e⟩ := j
  have u (y : ℝ) : Continuous (fun x => A (y,x)) := z.comp (continuous_const.prodMk continuous_id)
  have r (x : ℝ) : (A (s,x) : Angle) - (φ x : Angle) = 0 := by rw [l,w,sub_self]
  have a : A (s,0+2*π) - A (s,0) = (n:ℝ)*(2*π) := by
    have y := lift_difference (u s) b r (0+2*π) 0
    rw [e] at y
    linarith
  let B := fun v : ℝ × ℝ => A (v.1,v.2+2*π)
  have m : Continuous B := z.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  have f (v : ℝ × ℝ) : (B v : Angle) - (A v : Angle) = 0 := by
    unfold B
    rw [l,l,derivative_periodic (q _),sub_self]
  refine ⟨d t,_,u t,fun x => l (t,x),fun x => ?_⟩
  have v : A (t,x+2*π) - A (t,x) = (n:ℝ)*(2*π) :=
    (lift_difference m z f (t,x) (s,0)).trans a
  linarith

theorem preserve (p : Slab T F) (i : s ∈ Icc 0 T) (j : Turns (F s) n)
    (l : t ∈ Icc 0 T) : Turns (F t) n := by
  have d := p.track
  rw [← clip_eq i] at j
  rw [← clip_eq l]
  exact homotopy d.speed d.per d.nonzero j t

end Degree

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Degree.homotopy
#print axioms MigrationGeometry.Carrier.Degree.preserve

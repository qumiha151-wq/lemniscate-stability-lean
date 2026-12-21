import Migration.Carrier.FrozenFlux

/-! # Time differentiability on the open half-line and continuity to time zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable {F G : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {s t : ℝ}

def velocity (F : ℝ → ℝ → ℝ) (t s : ℝ) := deriv (fun x => F x s) t

structure Regular (F : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry F)
  diff : ∀ t > 0, ∀ s, DifferentiableAt ℝ (fun x => F x s) t
  trace : ∀ t > 0, ∀ s, ContinuousAt (Function.uncurry (velocity F)) (t,s)

namespace Regular

theorem of_derivative (c : Continuous (Function.uncurry F))
    (h : ∀ t > 0, ∀ s, HasDerivAt (fun x => F x s) (G t s) t)
    (v : ∀ t > 0, ∀ s, ContinuousAt (Function.uncurry G) (t,s)) : Regular F := by
  refine ⟨c,fun t r s => (h t r s).differentiableAt,fun t r s => ?_⟩
  apply (v t r s).congr
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds r)] with z q
  exact (h _ q z.2).deriv.symm

theorem d (b : Regular F) (h : 0 < t) (s : ℝ) :
    HasDerivAt (fun x => F x s) (velocity F t s) t := (b.diff _ h _).hasDerivAt

theorem spatial (c : Continuous f) : Regular (fun _ s => f s) :=
  of_derivative (G := fun _ _ => 0) (c.comp continuous_snd)
    (fun _ _ _ => hasDerivAt_const _ _) (fun _ _ _ => continuousAt_const)

theorem add (a : Regular F) (b : Regular G) : Regular (fun t s => F t s + G t s) :=
  of_derivative (G := fun t s => velocity F t s + velocity G t s) (a.cont.add b.cont)
    (fun _ k s => (a.d k s).add (b.d k s))
    (fun _ k s => (a.trace _ k s).add (b.trace _ k s))

theorem sub (a : Regular F) (b : Regular G) : Regular (fun t s => F t s - G t s) :=
  of_derivative (G := fun t s => velocity F t s - velocity G t s) (a.cont.sub b.cont)
    (fun _ k s => (a.d k s).sub (b.d k s))
    (fun _ k s => (a.trace _ k s).sub (b.trace _ k s))

theorem mul (a : Regular F) (b : Regular G) : Regular (fun t s => F t s * G t s) :=
  of_derivative (G := fun t s => velocity F t s * G t s + F t s * velocity G t s)
    (a.cont.mul b.cont) (fun _ k s => (a.d k s).mul (b.d k s))
    (fun _ k s => ((a.trace _ k s).mul b.cont.continuousAt).add
      (a.cont.continuousAt.mul (b.trace _ k s)))

theorem sin (a : Regular F) : Regular (fun t s => Real.sin (F t s)) :=
  of_derivative (G := fun t s => Real.cos (F t s) * velocity F t s)
    (Real.continuous_sin.comp a.cont) (fun _ k s => (a.d k s).sin)
    (fun _ k s => (Real.continuous_cos.comp a.cont).continuousAt.mul (a.trace _ k s))

theorem cos (a : Regular F) : Regular (fun t s => Real.cos (F t s)) :=
  of_derivative (G := fun t s => -Real.sin (F t s) * velocity F t s)
    (Real.continuous_cos.comp a.cont) (fun _ k s => (a.d k s).cos)
    (fun _ k s => (Real.continuous_sin.comp a.cont).neg.continuousAt.mul (a.trace _ k s))

theorem half (a : Regular F) : Regular (fun t s => F t s / 2) := by
  simpa only [div_eq_mul_inv] using a.mul (spatial (continuous_const (y := (2:ℝ)⁻¹)))

theorem square (a : Regular F) : Regular (fun t s => F t s ^2) := by
  simpa only [sq] using a.mul a

theorem integral (a : Regular F) (p : 0 < t) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..2*π, F x s)
      (∫ s in (0:ℝ)..2*π, velocity F t s) t := by
  apply cell_integral_d
  filter_upwards [lt_mem_nhds p] with u k s
  exact ⟨a.cont.continuousAt,a.trace u k s,a.d k s⟩

end Regular
end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.Regular.integral

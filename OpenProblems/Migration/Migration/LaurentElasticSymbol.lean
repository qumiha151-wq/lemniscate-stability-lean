import Migration.LaurentCosinePath
import Migration.LaurentBudgetTransfer

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

/-- Normalized angular residual with h the native duration, θ the angle,
and q its derivative in the local time variable ξ in [-1,1]. -/
def elasticResidual (h : ℝ) (θ q : Series) : Series :=
  let v := dx θ
  let w := dx v
  let s := convolve v v
  let H := convolve w w - scale (1/2) (convolve s s)
  scale 2 q + scale h (dx (dx w) + scale (5/2) (convolve s w) - convolve v (primitive H))

theorem elastic_clock {θ q : Series} (h : ℝ) (c : CosinePath θ) (d : CosinePath q) :
    CosineClock (elasticResidual h θ q) := by
  have v : CosinePath (dx θ) := c.symbol _
  have w : CosinePath (dx (dx θ)) := v.symbol _
  have s := v.prod v
  have H := (w.prod w).sub ((s.prod s).symbol (fun _ => 1/2))
  have fourth : CosinePath (dx (dx (dx (dx θ)))) := (w.symbol _).symbol _
  exact ((d.symbol (fun _ => 2)).add
    (((fourth.add ((s.prod w).symbol (fun _ => 5/2))).sub
      (v.prod (H.symbol primitiveSymbol))).symbol (fun _ => (h:ℂ)))).clock

theorem elastic_box {θ q : Series} {K : ℤ} (h : ℝ) (hk : 0≤K)
    (c : Box 16 K θ) (d : Box 16 K q) :
    Box 80 (5*K) (elasticResidual h θ q) := by
  have v : Box 16 K (dx θ) := c.twist_closed _
  have w : Box 16 K (dx (dx θ)) := v.twist_closed _
  have s := v.product v
  have H := ((w.product w).mono (by decide : (16:ℤ)+16 ≤ 16+16+(16+16))
    (by omega : K+K ≤ K+K+(K+K))).sub ((s.product s).twist_closed (fun _ => 1/2))
  have fourth : Box 16 K (dx (dx (dx (dx θ)))) := (w.twist_closed _).twist_closed _
  unfold elasticResidual
  dsimp only
  apply Box.add ((d.twist_closed _).mono (by decide) (by omega))
  apply Box.twist_closed
  apply Box.sub
  · apply Box.add (fourth.mono (by decide) (by omega))
    exact (((s.product w).twist_closed _).mono (by decide) (by omega))
  · exact (v.product (H.twist_closed _)).mono (by decide) (by omega)

/-- The degree-16 inputs are enough. There is no extra assumption on the
symmetry or bandwidth of the nonlinear residual after forming its primitive. -/
theorem elastic_budget {θ q : Series} {K : ℤ} (h : ℝ) (hk : 0≤K)
    (a : Box 16 K θ) (b : Box 16 K q) (c : CosinePath θ) (d : CosinePath q)
    {A : ℝ} (pos : 0<A)
    (rms : (∫ t in (-1:ℝ)..1, timeEnergy (elasticResidual h θ q) t)/2 ≤ A^2) :
    let p := elasticResidual h θ q
    Continuous (source p) ∧ (∫ t in (-1:ℝ)..1, source p t)/2 ≤ 30*A ∧
    (∀ t, 0 ≤ source p t ∧ source p t ≤ (13/2)*(30*A)) ∧
    ∀ (t : ℝ) (T : ℝ → ℂ), Continuous T → (∀ x, ‖T x‖=1) →
      let f := fun x => T x * value p (Real.arccos t) x
      MeanPrimitive f (centeredIntegral f) ∧
      ‖coeff f 0‖^2 + circleEnergy (centeredIntegral f) ≤ source p t ^ 2 :=
  archived_budget pos (elastic_clock h c d) (fun k e => (elastic_box h hk a b k e).1) rms

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.elastic_budget

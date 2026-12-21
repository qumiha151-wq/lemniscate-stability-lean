import PenalizedMigration.Carrier.PeriodicVariationCost

/-! # An arclength integral controls every excursion into the forbidden half plane -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap.Penalty
open Repeat RestartDuhamel.Charge
variable {v : ℂ} {X Y : ℝ → ℂ} {a r B R Γ γ : ℝ} {F : ℝ → ℝ → ℂ}
variable {f g k : ℝ → ℝ} {x y H : ℝ}

def measure (X : ℝ → ℂ) (φ : ℂ → ℝ) :=
  prim (fun s => φ (X s) * ‖deriv X s‖) (2*π)

def sensor (v : ℂ) (H : ℝ) (f : ℝ → ℝ) (z : ℂ) := f (H - height v z)

theorem sensor_cont (v : ℂ) (H : ℝ) (c : Continuous f) : Continuous (sensor v H f) :=
  c.comp (continuous_const.sub (Complex.continuous_re.comp (continuous_const.mul continuous_id)))

theorem potential (u : ‖v‖ = 1) (H : ℝ) (p : Function.Periodic X (2*π))
    (d : ContDiff ℝ 1 X) (i : x ∈ cell) (j : y ∈ cell)
    (c : Continuous f) (e : ∀ t, 0 ≤ f t) (h : ∀ t, HasDerivAt g (2*f t) t) :
    sensor v H g (X y) - sensor v H g (X x) ≤ measure X (sensor v H f) := by
  let A := sensor v H f ∘ X
  have a : Continuous A := (sensor_cont v H c).comp d.continuous
  have b := d.continuous_deriv le_rfl
  have z : Function.Periodic (sensor v H g ∘ X) (2*π) := fun s => congrArg (sensor v H g) (p s)
  have t (s : ℝ) : HasDerivAt (sensor v H g ∘ X) (2 * A s * -height v (deriv X s)) s :=
    (h _).comp s ((projected_d ((d.differentiable (by decide)) s).hasDerivAt v).const_sub H)
  have m := variation_cost (k := fun s => 2 * (A s * ‖deriv X s‖)) z t
    ((continuous_const.mul a).mul (height_continuous v b).neg)
    ((continuous_const (y := (2:ℝ))).mul (a.mul b.norm)) (fun s => ?_) i j
  · unfold prim at m
    rw [intervalIntegral.integral_const_mul] at m
    exact le_of_mul_le_mul_left m (by norm_num : (0:ℝ) < 2)
  · have q : 0 ≤ 2 * A s := mul_nonneg (by norm_num) (e _)
    rw [abs_mul,abs_of_nonneg q,abs_neg,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (projected_le u _) q

def depth (v : ℂ) (H : ℝ) (X : ℝ → ℂ) (x : ℝ) := ramp (H - height v (X x))
def area (v : ℂ) (H : ℝ) (X : ℝ → ℂ) :=
  prim (fun x => depth v H X x * ‖deriv X x‖) (2*π)

theorem depth_nn (v : ℂ) (H : ℝ) (X : ℝ → ℂ) (x : ℝ) : 0 ≤ depth v H X x :=
  le_max_right _ _

theorem depth_cont (v : ℂ) (H : ℝ) (d : Continuous X) : Continuous (depth v H X) :=
  ramp_cont.comp (continuous_const.sub (height_continuous v d))

theorem area_nonneg (v : ℂ) (H : ℝ) (X : ℝ → ℂ) : 0 ≤ area v H X :=
  intervalIntegral.integral_nonneg period_pos.le
    (fun s _ => mul_nonneg (depth_nn _ _ _ s) (norm_nonneg _))

theorem depth_cost (u : ‖v‖ = 1) (H : ℝ) (p : Function.Periodic X (2*π))
    (d : ContDiff ℝ 1 X) (i : x ∈ cell) (j : y ∈ cell) :
    depth v H X y ^ 2 - depth v H X x ^ 2 ≤ area v H X := by
  exact potential u H p d i j ramp_cont (fun _ => le_max_right _ _) ramp_square

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.potential
#print axioms MigrationGeometry.Carrier.Gap.Penalty.depth_cost

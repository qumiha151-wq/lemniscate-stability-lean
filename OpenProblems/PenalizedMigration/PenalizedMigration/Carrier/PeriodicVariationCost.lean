import PenalizedMigration.Carrier.ClippedHeight

/-! # On a closed period any scalar displacement costs twice its absolute size -/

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

theorem ordered_cost (p : Function.Periodic f (2*π)) (d : ∀ t, HasDerivAt f (g t) t)
    (c : Continuous g) (w : Continuous k) (b : ∀ t, |g t| ≤ k t)
    (i : x ∈ cell) (j : y ∈ cell) (l : x ≤ y) :
    2 * (f y - f x) ≤ prim k (2*π) := by
  have r := intervalIntegral.integral_mono_interval (f := fun s => k s + g s)
    (μ := volume) i.1 l j.2 (Eventually.of_forall (fun s => by change 0 ≤ k s + g s; linarith [(abs_le.mp (b s)).1]))
    ((w.add c).intervalIntegrable _ _)
  have e := intervalIntegral.integral_mono_on l
    (c.intervalIntegrable (μ := volume) _ _) (w.intervalIntegrable _ _)
    (fun s _ => (abs_le.mp (b s)).2)
  have m (a b : ℝ) : (∫ t in a..b, g t) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable _ _)
  have s := p 0
  rw [zero_add] at s
  rw [intervalIntegral.integral_add (w.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    intervalIntegral.integral_add (w.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    m,m,s] at r
  rw [m] at e
  unfold prim
  linarith

theorem variation_cost (p : Function.Periodic f (2*π)) (d : ∀ t, HasDerivAt f (g t) t)
    (c : Continuous g) (w : Continuous k) (b : ∀ t, |g t| ≤ k t)
    (i : x ∈ cell) (j : y ∈ cell) : 2 * (f y - f x) ≤ prim k (2*π) := by
  rcases le_total x y with l|l
  · exact ordered_cost p d c w b i j l
  have a : Function.Periodic (fun t => -f t) (2*π) := fun t => congrArg Neg.neg (p t)
  have h := ordered_cost a (g := fun t => -g t) (fun t => (d t).neg) c.neg w
    (fun t => by simpa only [abs_neg] using b t) j i l
  linarith

end Gap.Penalty

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Penalty.variation_cost

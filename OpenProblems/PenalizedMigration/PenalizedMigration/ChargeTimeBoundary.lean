import PenalizedMigration.ChargeClock
import PenalizedMigration.ChargeEndpoints
import PenalizedMigration.ChargeFieldRate

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

variable {h T : ℝ} {R c : ℝ → ℝ} {Z : ℝ → ℝ → ℝ}

/-- A time derivative specified in the interior and continuous up to
the two endpoints is the within-derivative at both endpoints. -/
theorem time_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hp : 0<T)
    (a : ContinuousOn f (Icc 0 T)) (b : ContinuousOn g (Icc 0 T))
    (d : ∀ s ∈ Ioo 0 T, HasDerivAt f (g s) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt f (g t) (Icc 0 T) t := by
  let D := fun s => (1 : ℝ →L[ℝ] ℝ).smulRight (g s)
  let W := fun e : E => (1 : ℝ →L[ℝ] ℝ).smulRight e
  have cw : Continuous W := (show ContDiff ℝ 1 W from contDiff_const.smulRight contDiff_id).continuous
  have q : ContinuousOn D (Icc 0 T) := cw.comp_continuousOn b
  exact derivative_to_edge (L:=D) isOpen_Ioo (convex_Ioo ..) (closure_Ioo hp.ne)
    a q (fun s hs => (d s hs).hasFDerivAt) ht

theorem clock_closed (q : ClockPath h T R c)
    (pos : ∀ t, 0<R t) (sm : ContDiffOn ℝ ∞ R (Icc 0 h)) :
    ContDiffOn ℝ ∞ c (Icc 0 T) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact q.cont.continuousOn
  | succ k ih =>
    have p : ContDiffOn ℝ k (fun t => R (c t)) (Icc 0 T) :=
      (contDiffOn_infty.mp sm k).comp ih q.into
    have v : ContDiffOn ℝ k (fun t => ((R (c t))⁻¹ ^ 4)) (Icc 0 T) :=
      (p.inv (fun t _ => (pos _).ne')).pow 4
    have d (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt c ((R (c t))⁻¹ ^ 4) (Icc 0 T) t :=
      time_boundary q.pos q.cont.continuousOn v.continuousOn q.speed ht
    have uq := uniqueDiffOn_Icc q.pos
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin uq]
    exact ⟨fun t ht => (d t ht).differentiableWithinAt,by simp,
      v.congr (fun t ht => (d t ht).derivWithin (uq t ht))⟩

open Parametric LengthGrowth.RotatingFront.Rows.Join
theorem labels_closed (hh : 0<h) {V : Family} (v : ∀ i, Jets h i V)
    (z : OdeTrace (clip hh.le V) Z) :
    ContDiffOn ℝ ∞ (Function.uncurry Z) (Icc 0 h ×ˢ (univ:Set ℝ)) := by
  have pv (j : ℕ) : Jets h j (omitFirst Z) :=
    carried_jets hh.le v z (Jets.frozen (H:=h) (f:=fun u => u.2) contDiff_snd j)
  have e : ContDiff ℝ ∞ (fun u : ℝ × ℝ => (((0,u.2):Plane),u.1)) :=
    (contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst
  exact (joint_closed hh pv).comp e.contDiffOn (fun _ hu => ⟨mem_univ _,hu.1⟩)

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.time_boundary
#print axioms MigrationGeometry.RestartDuhamel.Charge.clock_closed
#print axioms MigrationGeometry.RestartDuhamel.Charge.labels_closed

import Migration.DirectBuffer

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- Arbitrarily parametrized initial data. The launch parametrization
is retained in the conclusion, as is the entire global elastic orbit. -/
def Crosses (D : Panel) : Prop :=
  0 < D.t D.S ∧ ∃ B : SmoothPeriodicImmersion (Ioi 0),
    B.period = period ∧ B.HasElasticNormalVelocity ∧
    B.position 0 = D.Y D.S ∘ D.run.L D.S ∧
    (∀ t, 0 < t → ElasticSlab (B.position 0) t B.position (D.run.A D.S)) ∧
    (∀ x, 0 < (B.position 0 x).im) ∧ (∀ x, (B.position (D.t D.S) x).im < -(1/1000))

structure Ends (P : ℕ → Panel) (n : ℕ) : Prop where
  radius : (P 0).ρ 0 ≤ 19/2
  finish : ∀ x, ((P 0).Y 0 x).im ≤ -(7/1000)
  start : ∀ x, 0 < ((P n).Y (P n).S x).im

theorem Ends.crosses {P : ℕ → Panel} {n : ℕ} (endpts : Ends P n)
    {d : ℕ → ℝ}
    (segments : ∀ j ≤ n, Segment ((P j).seen 0) ((P j).seen (P j).S) (d j))
    (joins : ∀ i < n, (P i).Joins (P (i+1))) (zero : (P 0).t 0 = 0)
    (total : (∑ j ∈ Finset.range (n+1), d j) ≤ 1/200000) :
    (P n).Crosses := by
  have seg := Segment.chain (Y := fun i => (P i).seen 0)
    (Z := fun i => (P i).seen (P i).S) segments
    (fun i hi => le_of_eq (congrArg (moment 320000) (joins i hi).agree.symm))
  obtain ⟨c,pr,un,len,hi⟩ := (P 0).first zero endpts.radius endpts.finish
  let D := P n
  have h : D.orbit D.S 0 = D.Y D.S ∘ D.run.L D.S := D.launch_position D.final_mem
  refine ⟨D.positive D.S ⟨D.size,le_rfl⟩,D.run.B D.S,D.run.flows.periods D.S,
    D.run.flows.elastic D.S,h,?_,?_,seg.below c pr un len hi total⟩
  · intro t ht
    have a := (D.run.flows.orbits D.S).motion t ht
    rw [a.2.1]
    exact a
  · intro x
    change 0 < (D.orbit D.S 0 x).im
    rw [h]
    exact endpts.start _

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Ends.crosses

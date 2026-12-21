import Migration.Carrier.FamilyBounds

/-! # Bounds for the zero-initial-data solution with an integrable forcing term -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} {R : ι → ℝ} {F G : ι → ℝ → ℝ} {g : ℝ → ℝ} {L : ℝ}

theorem Bound.congr (a : Bound L R F) (e : ∀ i s, F i s = G i s) : Bound L R G :=
  funext (fun i => funext (e i)) ▸ a

theorem Bound.accumulate (a : Bound L R F) (c : ∀ i, Continuous (G i)) (l : 0 < L)
    (b : ∀ i, area L (G i) ≤ R i) (h : Continuous g) :
    Bound L R (fun i => prim (fun s => F i s + g s * G i s)) := by
  apply ((a.integrate l).add (weight c l b h)).congr
  intro i s
  unfold prim
  exact (intervalIntegral.integral_add ((a.cont i).intervalIntegrable _ _)
    ((h.mul (c i)).intervalIntegrable _ _)).symm

theorem first_bounds (c : ∀ i, Continuous (F i)) (l : 0 < L)
    (b : ∀ i, area L (F i) ≤ R i) :
    Bound L R (fun i => stretch (F i)) ∧ Bound L R (fun i => spin (F i)) := by
  constructor
  · apply (Bound.weight c l b ((continuous_const (y := (2*stress)⁻¹)).mul ty_cont)).congr
    intro i s
    simp only [stretch,Pi.mul_apply,mul_assoc]
  apply (Bound.weight c l b ((continuous_const (y := stress⁻¹)).mul tx_cont)).congr
  intro i s
  simp only [spin,Pi.mul_apply,mul_assoc]

theorem second_bounds (c : ∀ i, Continuous (F i)) (l : 0 < L)
    (b : ∀ i, area L (F i) ≤ R i) :
    Bound L R (fun i => run (F i)) ∧ Bound L R (fun i => rise (F i)) := by
  obtain ⟨a,d⟩ := first_bounds c l b
  constructor
  · apply (((a.mul tx_cont).sub (d.mul ty_cont)).accumulate c l b
      ((k_cont.mul tx_cont).div_const (2*stress^2))).congr
    intro i s
    unfold run
    congr 1
    funext r
    simp only [flux,Pi.mul_apply]
    ring
  apply (((a.mul ty_cont).add (d.mul tx_cont)).accumulate c l b
    ((k_cont.mul ty_cont).div_const (2*stress^2))).congr
  intro i s
  unfold rise
  congr 1
  funext r
  simp only [flux,Pi.mul_apply]
  ring

def particular (f : ℝ → ℝ) := Chart.v (run f) (rise f)

theorem particular_bound (c : ∀ i, Continuous (F i)) (l : 0 < L)
    (b : ∀ i, area L (F i) ≤ R i) : Bound L R (fun i => particular (F i)) := by
  obtain ⟨a,d⟩ := second_bounds c l b
  exact (a.mul ty_cont.neg).add (d.mul tx_cont)

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.particular_bound

import Migration.Carrier.PrimitiveBounds

/-! # The canonical inverse has an L1 to uniform bound -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} {R : ι → ℝ} {F G : ι → ℝ → ℝ} {g : ℝ → ℝ} {L : ℝ}

theorem period_pos : 0 < 2*π := mul_pos two_pos pi_pos

theorem lifted_bound (c : ∀ i, Continuous (F i))
    (b : ∀ i, area (2*π) (F i) ≤ R i) :
    Bound (2*π) R (fun i => lifted (F i) 0 0) := by
  obtain ⟨a,d⟩ := second_bounds c period_pos b
  have v := (a.last period_pos.le).mul (continuous_const (y := -1/step))
  have w := (d.last period_pos.le).mul (continuous_const (y := -1/step))
  have cx := continuous_iff_continuousAt.mpr fun s => (X_d s).continuousAt
  have cy := continuous_iff_continuousAt.mpr fun s => (Y_d s).continuousAt
  have x := (v.mul cx).sub (w.mul cy)
  have y := (v.mul cy).add (w.mul cx)
  apply ((particular_bound c period_pos b).add
    ((x.mul ty_cont.neg).add (y.mul tx_cont))).congr
  intro i s
  simp only [particular,lifted,horiz,vert,mode,Chart.v,Pi.neg_apply]
  ring

theorem Bound.remove (a : Bound (2*π) R F) :
    Bound (2*π) R (fun i => Carrier.remove (F i)) := by
  have h := (((a.mul ty_cont).integrate period_pos).last period_pos.le).mul
    (ty_cont.neg.div_const (4*π/3))
  have v := (((a.mul tx_cont).integrate period_pos).last period_pos.le).mul
    (tx_cont.neg.div_const (2*π/3))
  apply (a.add (h.add v)).congr
  intro i s
  simp only [Carrier.remove,moment,translate,Pi.neg_apply]
  ring

def Source := {f : ℝ → ℝ // Continuous f}

theorem inverse_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ℝ, Continuous f →
      ∀ s ∈ Icc 0 (2*π), |inverse f s| ≤ C * area (2*π) f := by
  obtain ⟨C,p,d⟩ := (lifted_bound (F := fun i : Source => i.val)
    (fun i => i.property) (fun _ => le_rfl)).remove.estimate
  exact ⟨C,p,fun f c => d ⟨f,c⟩⟩

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.lifted_bound
#print axioms MigrationGeometry.Carrier.inverse_estimate

import Migration.Carrier.UniformInverse

/-! # Eliminating all homogeneous solutions on three consecutive periods -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable (V : Jet) {a b c s t : ℝ}


def diff2 {E : Type} [Sub E] (F : ℝ → E) (s : ℝ) :=
  (F (s+2*π+2*π) - F (s+2*π)) - (F (s+2*π) - F s)

theorem diff_forcing (s : ℝ) : diff2 V.v s = diff2 (particular V.J) s := by
  have b := forced V.cJ
  let W := b.field V.cJ
  have n : Null (V.mix W 1 (-1)).v := by
    refine ⟨_,rfl,fun t => ?_⟩
    rw [mix_J,show W.J t = V.J t from b.solve V.cJ t]
    ring
  have e := n.second_difference s
  simp only [mix] at e
  change diff2 V.v s = diff2 W.v s
  unfold diff2
  linear_combination e

theorem second_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ V : Jet, ∀ s ∈ Icc 0 (2*π),
      |diff2 V.v s| ≤ C * area (6*π) V.J := by
  obtain ⟨C,p,h⟩ := (particular_bound (F := fun V : Jet => V.J)
    (fun V => V.cJ) (L := 6*π) (by positivity) (fun _ => le_rfl)).estimate
  refine ⟨4*C,by positivity,fun V s u => ?_⟩
  rw [V.diff_forcing]
  have a := h V s ⟨u.1,by linarith [u.2,pi_pos]⟩
  have b := h V (s+2*π) ⟨by linarith [u.1,pi_pos],by linarith [u.2,pi_pos]⟩
  have c := h V (s+2*π+2*π) ⟨by linarith [u.1,pi_pos],by linarith [u.2]⟩
  rw [abs_le] at a b c ⊢
  unfold diff2
  constructor <;> linarith

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.diff_forcing
#print axioms MigrationGeometry.Carrier.Jet.second_estimate

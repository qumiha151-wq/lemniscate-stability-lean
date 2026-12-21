import Migration.Carrier.MaximizingLimit

/-! # The shifted equation error is controlled by the variational deficit -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Jet
variable {V W : Jet} {s t : ℝ}
variable {A : ℕ → Jet} {f : ℝ → ℝ}

def shiftError (V : Jet) (s : ℝ) := V.v s + best * V.J s

theorem shiftError_preimage (h : V.Centered) :
    ∃ W : Jet, W.Centered ∧ W.J = V.shiftError := by
  obtain ⟨W,j,e⟩ := h.preimage
  refine ⟨W.mix V 1 best,j.mix h _ _,?_⟩
  funext s
  rw [mix_J,e,one_mul]
  rfl

theorem shiftError_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ V : Jet, V.Centered → mass V.shiftError ≤ B * V.deficit := by
  obtain ⟨D,p,k⟩ := energy_bound
  refine ⟨D+best,add_pos p best_pos,fun V h => ?_⟩
  obtain ⟨W,j,e⟩ := shiftError_preimage h
  have r : moment V.v W.J + best * moment V.J W.J = mass W.J := by
    conv_rhs => unfold mass; left; rw [e]
    rw [moment_comm V.v,moment_comm V.J,moment_comm V.shiftError]
    have a := moment_mix W.cJ V.cv V.cJ 1 best
    simp only [one_mul] at a
    exact a.symm
  have a := deficit_cross h j
  rw [r] at a
  have v : W.deficit ≤ (D+best) * mass W.J := by
    unfold deficit
    linarith [(le_abs_self W.energy).trans (k W j)]
  rw [← e]
  rcases (mass_nn W.J).eq_or_lt with z|z
  · rw [← z]; exact mul_nonneg (add_pos p best_pos).le (deficit_nn _ h)
  apply le_of_mul_le_mul_right _ z
  linarith [mul_le_mul_of_nonneg_left v (deficit_nn _ h)]

theorem Maximizing.shiftError_small (h : Maximizing A) :
    Tendsto (fun n => mass (A n).shiftError) atTop (𝓝 0) := by
  obtain ⟨B,_,k⟩ := shiftError_bound
  have t := (tendsto_const_nhds (x := B)).mul h.tend
  rw [mul_zero] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => mass_nn _) (fun n => k _ (h.unit n).1)

end Jet

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Jet.shiftError_bound
#print axioms MigrationGeometry.Carrier.Jet.Maximizing.shiftError_small

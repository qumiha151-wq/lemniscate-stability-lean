import Migration.MildMajorant
import Migration.MildContinuous

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


/-- Fourier formulation of the forced fourth-order heat equation.
Time derivatives are only needed in the interior. -/
structure ModePath (a b : ℝ) (u g : ℝ → ℝ → ℂ) : Prop where
  cont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc 0 period)
  source : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc 0 period)
  modal : ∀ s ∈ Ioo a b, ∀ n : ℤ, HasDerivAt (fun t => coeff (u t) n)
    (coeff (g s) n - (n:ℂ)^4 * coeff (u s) n) s

variable {a b T s : ℝ} {u g : ℝ → ℝ → ℂ}

/-- Transport to a strictly later time so that even time derivatives
are dominated by one summable series. -/
theorem ModePath.backward (p : ModePath a b u g) (m : ℕ) (x : ℝ) (hT : b < T) :
    ContinuousOn (fun s => readout m (T-s) (u s) x) (Icc a b) ∧
    ∀ s ∈ Ioo a b, HasDerivAt (fun r => readout m (T-r) (u r) x)
      (readout m (T-s) (g s) x) s := by
  obtain ⟨cu,U,_,hu⟩ := mode_control p.cont
  obtain ⟨_,G,_,hg⟩ := mode_control p.source
  have sm := amp_sum m (sub_pos.mpr hT)
  let X := fun (n : ℤ) (s : ℝ) => amp m (T-s) n * (coeff (u s) n * Field.wave n x)
  let Y := fun (n : ℤ) (s : ℝ) => amp m (T-s) n * (coeff (g s) n * Field.wave n x)
  have bx (n : ℤ) (s : ℝ) (hs : s ∈ Icc a b) :
      ‖X n s‖ ≤ ‖amp m (T-b) n‖ * U :=
    bounded_term (sub_le_sub_left hs.2 T) m x n (hu n s hs)
  have by' (n : ℤ) (s : ℝ) (hs : s ∈ Ioo a b) :
      ‖Y n s‖ ≤ ‖amp m (T-b) n‖ * G :=
    bounded_term (sub_le_sub_left hs.2.le T) m x n (hg n s (Ioo_subset_Icc_self hs))
  have cx (n : ℤ) : ContinuousOn (X n) (Icc a b) := by
    have c : Continuous (fun s => amp m (T-s) n) := by unfold amp; fun_prop
    exact c.continuousOn.mul ((cu n).mul continuousOn_const)
  have step (n : ℤ) (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt (X n) (Y n s) s :=
    backward_mode m x T n (p.modal s hs n)
  refine ⟨continuousOn_tsum cx (sm.mul_right U) bx,?_⟩
  intro s hs
  have su : Summable (fun n => X n s) :=
    .of_norm_bounded (sm.mul_right U) (fun n => bx n s (Ioo_subset_Icc_self hs))
  exact hasDerivAt_tsum_of_isPreconnected (sm.mul_right G) isOpen_Ioo
    isPreconnected_Ioo step by' hs su hs

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.ModePath.backward

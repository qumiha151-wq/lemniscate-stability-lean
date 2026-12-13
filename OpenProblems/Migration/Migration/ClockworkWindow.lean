import Migration.FluxFinal

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

/-- Costs already paid for an entire history control any truncation.
The rate on each slice is nonnegative by its defining inequality. -/
theorem shorten {X : ℝ → ℝ → ℂ} {T E : ℝ} (w : Windows X T E)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∃ e ≤ E, Windows X t e := by
  induction w with
  | start =>
    rw [le_antisymm ht.2 ht.1]
    exact ⟨0,le_rfl,.start⟩
  | @step a b e k P old ha ab cp dp slice bound ih =>
    have mono : MonotoneOn P (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) cp
      · rw [interior_Icc]
        exact fun u hu => (dp u hu).differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        obtain ⟨σ,⟨m⟩,h⟩ := slice u hu
        have := mul_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) h)
        exact this.elim (fun v => v.1.le) (fun v => False.elim ((not_lt.mpr (by positivity : 0 ≤ σ^4)) v.2))
    have k0 : 0 ≤ k := (sub_nonneg.mpr
      (mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab)).trans bound
    rcases le_total t a with h|h
    · obtain ⟨d,le,q⟩ := ih ⟨ht.1,h⟩
      exact ⟨d,le.trans (le_add_of_nonneg_right k0),q⟩
    have sub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
    exact ⟨e+k,le_rfl,.step old ha h (cp.mono (Icc_subset_Icc_right ht.2))
      (fun u hu => dp u (sub hu)) (fun u hu => slice u (sub hu))
      ((sub_le_sub_right (mono ⟨h,ht.2⟩ (right_mem_Icc.mpr ab) ht.2) _).trans bound)⟩

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.shorten

import Migration.MaterialTimeFold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace MigrationGeometry.RestartDuhamel.OneSided

def branchCoord (a b t:ℝ) := (a+b-2*t)/(b-a)
def unfoldTime (a b t:ℝ) := Real.arccos (branchCoord a b t)

theorem branch_range {a b t:ℝ} (ab:a<b) (ht:t∈Icc a b) :
    branchCoord a b t∈Icc (-1) 1 := by
  unfold branchCoord
  exact ⟨(le_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith [ht.2]),
    (div_le_iff₀ (sub_pos.mpr ab)).mpr (by linarith [ht.1])⟩

theorem branch_interior {a b t:ℝ} (ab:a<b) (ht:t∈Ioo a b) :
    branchCoord a b t∈Ioo (-1) 1 := by
  unfold branchCoord
  exact ⟨(lt_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith [ht.2]),
    (div_lt_iff₀ (sub_pos.mpr ab)).mpr (by linarith [ht.1])⟩

theorem branch_smooth (a b:ℝ) : ContDiff ℝ ∞ (branchCoord a b) :=
  (contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const _

theorem unfold_continuous (a b:ℝ) : Continuous (unfoldTime a b) :=
  Real.continuous_arccos.comp (branch_smooth a b).continuous

theorem unfold_smooth {a b:ℝ} (ab:a<b) :
    ContDiffOn ℝ ∞ (unfoldTime a b) (Ioo a b) := by
  intro t ht
  obtain ⟨lo,hi⟩:=branch_interior ab ht
  exact ((Real.contDiffAt_arccos lo.ne' hi.ne).comp t (branch_smooth a b).contDiffAt).contDiffWithinAt

theorem unfold_interior {a b t:ℝ} (ab:a<b) (ht:t∈Ioo a b) :
    unfoldTime a b t∈Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr (branch_interior ab ht).2,Real.arccos_lt_pi.mpr (branch_interior ab ht).1⟩

theorem fold_unfold {a b t:ℝ} (ab:a<b) (ht:t∈Icc a b) :
    foldTime a b (unfoldTime a b t)=t := by
  obtain ⟨lo,hi⟩:=branch_range ab ht
  rw [foldTime,unfoldTime,Real.cos_arccos lo hi,branchCoord]
  field_simp [(sub_pos.mpr ab).ne']
  ring

theorem unfold_fold {a b u:ℝ} (ab:a<b) (hu:u∈Icc 0 Real.pi) :
    unfoldTime a b (foldTime a b u)=u := by
  have coord : branchCoord a b (foldTime a b u)=Real.cos u := by
    unfold branchCoord foldTime
    field_simp [(sub_pos.mpr ab).ne']
    ring
  rw [unfoldTime,coord,Real.arccos_cos hu.1 hu.2]

theorem unfold_start {a b:ℝ} (ab:a<b) : unfoldTime a b a=0 := by
  simpa only [fold_start] using unfold_fold ab (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)

theorem unfold_end {a b:ℝ} (ab:a<b) : unfoldTime a b b=Real.pi := by
  simpa only [fold_end] using unfold_fold ab (show Real.pi∈Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩)

/-- The singular inverse derivative at the endpoints is only used in the
interior, where it cancels the weight from the physical time fold. -/
theorem unfold_deriv_cancels {a b t:ℝ} (ab:a<b) (ht:t∈Ioo a b) :
    deriv (unfoldTime a b) t*((b-a)*Real.sin (unfoldTime a b t)/2)=1 := by
  have du:=((unfold_smooth ab).differentiableOn (by simp) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have derivComp:=(fold_deriv a b (unfoldTime a b t)).comp t du.hasDerivAt
  have eq : (foldTime a b ∘ unfoldTime a b) =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy using fold_unfold ab (Ioo_subset_Icc_self hy)
  have v:=derivComp.unique ((hasDerivAt_id t).congr_of_eventuallyEq eq)
  exact (mul_comm ..).trans v

end MigrationGeometry.RestartDuhamel.OneSided
#print axioms MigrationGeometry.RestartDuhamel.OneSided.unfold_deriv_cancels

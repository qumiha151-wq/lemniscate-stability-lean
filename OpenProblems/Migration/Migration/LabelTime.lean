import Migration.LabelBlocks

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
open Evolution

variable (P : Panel)

/-- The time coordinate increases backwards, from the reference endpoint. -/
def Clock : Prop := ∀ a ∈ Ioo 0 P.S, HasDerivAt P.t (P.ρ a ^ 4) a

theorem monotone (t : P.Clock) : StrictMonoOn P.t (Icc 0 P.S) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) P.st.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(t x hx).deriv]
  exact pow_pos (P.hr x (Ioo_subset_Icc_self hx)) _

theorem inverse_time (t : P.Clock) {b : ℝ} (hb : b ∈ Ioc 0 P.S) :
    ∃ c : ℝ → ℝ, Continuous c ∧ c (P.t 0) = 0 ∧ c (P.t b) = b ∧
      ∀ u ∈ Ioo (P.t 0) (P.t b), c u ∈ Ioo 0 b ∧ P.t (c u) = u ∧
        HasDerivAt c (P.ρ (c u) ^ 4)⁻¹ u := by
  have mono : StrictMonoOn P.t (Icc 0 b) := (P.monotone t).mono (Icc_subset_Icc_right hb.2)
  have aa : (0:ℝ) ∈ Icc 0 b := ⟨le_rfl,hb.1.le⟩
  have bb : b ∈ Icc 0 b := ⟨hb.1.le,le_rfl⟩
  have h := (mono aa bb hb.1).le
  let f : Icc 0 b → Icc (P.t 0) (P.t b) := fun x =>
    ⟨P.t x,mono.monotoneOn aa x.property x.property.1,mono.monotoneOn x.property bb x.property.2⟩
  have onto : Function.Surjective f := by
    intro y
    have cont : ContinuousOn P.t (Icc 0 b) := P.st.continuous.continuousOn
    obtain ⟨x,hx,eq⟩ := cont.surjOn_Icc aa bb y.property
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  let e := StrictMono.orderIsoOfSurjective f (fun x y xy => mono x.property y.property xy) onto
  let c := fun u : ℝ => (e.symm (projIcc _ _ h u)).val
  have cc : Continuous c :=
    continuous_subtype_val.comp (e.symm.toHomeomorph.continuous.comp continuous_projIcc)
  have mem (u : ℝ) : c u ∈ Icc 0 b := Subtype.property _
  have val (u : ℝ) (hu : u ∈ Icc (P.t 0) (P.t b)) : P.t (c u) = u := by
    have inv := congrArg Subtype.val (e.apply_symm_apply (projIcc _ _ h u))
    exact inv.trans (congrArg Subtype.val (projIcc_of_mem h hu))
  refine ⟨c,cc,mono.injOn (mem _) aa (val _ ⟨le_rfl,h⟩),
    mono.injOn (mem _) bb (val _ ⟨h,le_rfl⟩),?_⟩
  intro u hu
  have m := mem u
  have v := val u (Ioo_subset_Icc_self hu)
  have bnd : c u ∈ Ioo 0 b := by
    rw [← v] at hu
    exact ⟨(mono.lt_iff_lt aa m).mp hu.1,(mono.lt_iff_lt m bb).mp hu.2⟩
  refine ⟨bnd,v,?_⟩
  have s : c u ∈ Ioo 0 P.S := ⟨bnd.1,bnd.2.trans_le hb.2⟩
  apply HasDerivAt.of_local_left_inverse cc.continuousAt (t _ s)
    (pow_ne_zero _ (P.hr _ (Ioo_subset_Icc_self s)).ne')
  filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
  exact val y (Ioo_subset_Icc_self hy)

end Panel

end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.monotone
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.inverse_time

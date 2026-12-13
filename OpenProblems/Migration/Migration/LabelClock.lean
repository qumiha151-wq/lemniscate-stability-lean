import Migration.SquareClock
import Migration.VariationSpatialIntegral
import Migration.VariationPartial
import Migration.VariationTimeInverse

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open PhysicalModes
set_option maxHeartbeats 1000000

/-- The signed spatial primitive depends smoothly on both arguments. -/
theorem label_primitive {v : ℝ → ℝ → ℝ} (sm : ContDiff ℝ ∞ (Function.uncurry v)) :
    ContDiff ℝ ∞ (fun z : Plane => ∫ x in (0:ℝ)..z.2, v z.1 x) := by
  let one : TimePath 0 := ContinuousMap.const _ 1
  have p : Regular 0 (fun z _ => v z.1 z.2) := by
    refine ⟨fun z => v z.1 z.2 • one, sm.smul (contDiff_const (c := one)), ?_⟩
    intro z t
    exact mul_one (v z.1 z.2)
  exact (p.spatialIntegral contDiff_snd).slice_smooth (t := 0) ⟨le_rfl,le_rfl⟩

/-- Choose a clock chart around the inverse value. Its open domain is
specified by two forward evaluations, before inverse continuity is known. -/
theorem label_inverse_smooth {T c : ℝ → ℝ → ℝ}
    (sm : ContDiff ℝ ∞ (Function.uncurry T))
    (inc : ∀ s, StrictMono (T s)) (pos : ∀ s t, 0 < deriv (T s) t)
    (inv : ∀ s x, T s (c s x) = x) : ContDiff ℝ ∞ (Function.uncurry c) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let d := c z.1 z.2 - 1
  let U := fun s x => T s (x+d)
  let L := fun s x => c s x - d
  have su : ContDiff ℝ ∞ (Function.uncurry U) :=
    sm.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  have cu (a : ℝ) : Continuous (fun p : Plane => U p.1 a) :=
    su.continuous.comp (continuous_fst.prodMk continuous_const)
  let J := {p : Plane | U p.1 0 < p.2} ∩ {p : Plane | p.2 < U p.1 2}
  have oj : IsOpen J :=
    (isOpen_lt (cu 0) continuous_snd).inter (isOpen_lt continuous_snd (cu 2))
  have ui (s : ℝ) : StrictMono (U s) := fun _ _ lt => inc s (add_lt_add_left lt d)
  have eq (s x : ℝ) : U s (L s x) = x := by
    unfold U L
    rw [sub_add_cancel, inv]
  have jz : z ∈ J := by
    have lc : L z.1 z.2 = 1 := by unfold L d; ring
    have e := eq z.1 z.2
    rw [lc] at e
    exact ⟨((ui z.1) zero_lt_one).trans_eq e,
      e.symm.trans_lt (ui z.1 (by norm_num : (1:ℝ)<2))⟩
  have cp : ContDiffOn ℝ ∞ (Function.uncurry L) J := by
    apply smooth_clock_inverse (T := U) (H := 2) oj su.contDiffOn ui
    · intro s t _
      have st : ContDiff ℝ ∞ (T s) := sm.comp (contDiff_const.prodMk contDiff_id)
      have e : HasDerivAt (U s) (deriv (T s) (t+d)) t := by
        simpa only [U, Function.comp_def, mul_one] using! ((st.differentiable (by simp) (t+d)).hasDerivAt.comp t
          ((hasDerivAt_id' t).add_const d))
      rw [e.deriv]
      exact pos s _
    · intro p hp
      have e := eq p.1 p.2
      exact ⟨⟨(ui p.1).lt_iff_lt.mp (hp.1.trans_eq e.symm),
        (ui p.1).lt_iff_lt.mp (e.trans_lt hp.2)⟩, e⟩
  have e : Function.uncurry c = fun p : Plane => L p.1 p.2 + d :=
    funext fun p => (sub_add_cancel _ _).symm
  rw [e]
  exact (cp.contDiffAt (oj.mem_nhds jz)).add contDiffAt_const

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.label_primitive
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.label_inverse_smooth


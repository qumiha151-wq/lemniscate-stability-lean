import Migration.AngularPhysicalEvolution

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngleRecovery
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- Uniformity for all labels requires compactness of one period only. -/
theorem tube {Y : ℝ → ℝ → ℂ} (c : Continuous (Function.uncurry Y))
    {a : ℝ} (per : ∀ t, Function.Periodic (Y t) period)
    (low : ∀ x, (Y a x).im < 0) :
    ∀ᶠ t in 𝓝 a, ∀ x, (Y t x).im < 0 := by
  let W := {z : ℝ × ℝ | (Y z.1 z.2).im < 0}
  have op : IsOpen W := isOpen_lt (Complex.continuous_im.comp c) continuous_const
  have sub : ({a} : Set ℝ) ×ˢ Icc (0:ℝ) period ⊆ W := by
    rintro ⟨b,x⟩ ⟨hb,-⟩
    have e : b = a := hb
    subst b
    exact low x
  obtain ⟨U,V,oU,_,haU,hV,w⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
  filter_upwards [oU.mem_nhds (haU (mem_singleton a))] with t ht
  intro x
  obtain ⟨y,hy,e⟩ := (per t).exists_mem_Ico₀ period_pos x
  rw [e]
  exact w (show (t,y) ∈ U ×ˢ V from ⟨ht,hV (Ico_subset_Icc_self hy)⟩)

theorem earlier {T : ℝ} (hp : 0<T) {Y : ℝ → ℝ → ℂ}
    (c : ContinuousOn (Function.uncurry Y) (Icc 0 T ×ˢ (univ : Set ℝ)))
    (per : ∀ t∈Icc 0 T, Function.Periodic (Y t) period)
    (low : ∀ x, (Y T x).im < 0) :
    ∃ t ∈ Ioo 0 T, ∀ x, (Y t x).im < 0 := by
  let P := projIcc (0:ℝ) T hp.le
  have cp : Continuous P := continuous_projIcc
  have d : Continuous (Function.uncurry (fun t => Y (P t).val)) :=
    c.comp_continuous ((cp.comp continuous_fst).subtype_val.prodMk continuous_snd)
      (fun z => ⟨(P z.1).property,mem_univ _⟩)
  have ev := tube (a:=T) d (fun t => per _ (P t).property)
    (by simpa only [P,projIcc_of_mem hp.le (right_mem_Icc.mpr hp.le)] using low)
  have e : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo (0:ℝ) T := Ioo_mem_nhdsLT hp
  obtain ⟨s,hs,q⟩ := (e.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨s,hs,?_⟩
  simpa only [P,projIcc_of_mem hp.le (Ioo_subset_Icc_self hs)] using q

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.tube
#print axioms MigrationGeometry.RestartDuhamel.Charge.earlier

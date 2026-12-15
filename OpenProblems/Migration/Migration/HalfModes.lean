import Migration.HalfPhysical

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {a b M : ℝ} {z g : ℝ → ℝ → ℝ}

theorem strong_modes
    (cz : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ Icc 0 period))
    (cg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc 0 period))
    (c4 : ContinuousOn (fun w : ℝ × ℝ => iteratedDeriv 4 (z w.1) w.2)
      (Icc a b ×ˢ Icc 0 period))
    (sm : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (z t))
    (per : ∀ t ∈ Icc a b, Function.Periodic (z t) period)
    (sc : ∀ t ∈ Ioo a b, Continuous (g t))
    (rate : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun u => z u x)
      (g t x - iteratedDeriv 4 (z t) x) t) :
    ModePath a b (fun t => liftAngle (z t)) (fun t => liftAngle (g t)) := by
  let F := fun t => liftAngle (z t)
  let G := fun t => liftAngle (g t)
  let D := fun t x => G t x - iteratedDeriv 4 (F t) x
  have hf : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc 0 period) :=
    Complex.continuous_ofReal.comp_continuousOn cz
  have hg : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc 0 period) :=
    Complex.continuous_ofReal.comp_continuousOn cg
  have hd : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ Icc 0 period) := by
    apply (hg.sub (Complex.continuous_ofReal.comp_continuousOn c4)).congr
    rintro ⟨t,x⟩ ht
    change G t x - iteratedDeriv 4 (liftAngle (z t)) x =
        G t x - ((iteratedDeriv 4 (z t) x:ℝ):ℂ)
    rw [lift_jet (sm t ht.1) le_rfl]
  have sub : Ioo a b ×ˢ Icc 0 period ⊆ Icc a b ×ˢ Icc 0 period :=
    Set.prod_mono Ioo_subset_Icc_self (Subset.refl _)
  have d (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) (_hx : x ∈ Icc 0 period) :
      HasDerivAt (fun u => F u x) (D t x) t := by
    apply (rate t ht x).ofReal_comp.congr_deriv
    unfold D F
    rw [lift_jet (sm t (Ioo_subset_Icc_self ht)) le_rfl,Complex.ofReal_sub]
    rfl
  refine ⟨hf,hg,?_⟩
  intro t ht n
  have diff := coeff_time (F:=F) (D:=D) isOpen_Ioo (hf.mono sub) (hd.mono sub) d n ht
  have st := Ioo_subset_Icc_self ht
  have smooth : ContDiff ℝ 4 (F t) := (lift_smooth (sm t st)).of_le (by decide)
  have source : Continuous (G t) := Complex.continuous_ofReal.comp (sc t ht)
  apply diff.congr_deriv
  rw [show D t = fun x => G t x - iteratedDeriv 4 (F t) x from rfl,
    coeff_sub source (smooth.continuous_iteratedDeriv 4 le_rfl),
    coeff_iterated_four (lift_periodic (per t st)) smooth]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.strong_modes

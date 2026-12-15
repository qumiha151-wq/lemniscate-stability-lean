import Migration.SlopeLoss

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem slice_family (Q : Panel) {l b T : ℝ}
    (age : ∀ s ∈ Ioo l b, T < Q.t s) :
    ∃ D : SmoothPeriodicImmersion (Ioo l b), D.position = observed Q.run.B (fun s => Q.t s-T) ∧
      D.period = PhysicalModes.period ∧
      ∀ s ∈ Ioo l b, D.frameNormal s = response Q.run.B (deriv Q.t s) s (Q.t s - T) := by
  have sm : ContDiffOn ℝ ∞ (fun s => Q.t s-T) (Ioo l b) := (Q.st.sub contDiff_const).contDiffOn
  have pos : ∀ s ∈ Ioo l b, 0 < Q.t s - T := fun s hs => sub_pos.mpr (age s hs)
  have p := Q.run.flows.toEvolution
  have smooth : ContDiffOn ℝ ∞ (Function.uncurry (observed Q.run.B (fun s => Q.t s-T))) (Ioo l b ×ˢ univ) := by
    have ct := sm.comp (contDiffOn_fst (s:=Ioo l b ×ˢ (univ : Set ℝ)))
      (fun _ hz => hz.1)
    exact p.smooth.comp (contDiffOn_fst.prodMk (ct.prodMk contDiffOn_snd))
      (fun z hz => ⟨mem_univ _,pos _ hz.1,hz.2⟩)
  let D : SmoothPeriodicImmersion (Ioo l b) :=
    ⟨isOpen_Ioo, PhysicalModes.period, period_pos, observed Q.run.B (fun s => Q.t s-T), smooth,
      fun s hs => p.periodic s _ (pos s hs), fun s hs => (Q.run.B s).immersion _ (pos s hs)⟩
  refine ⟨D,rfl,rfl,?_⟩
  intro s hs
  funext x
  have dt := (sm.differentiableOn (by simp) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have eq := p.change_clock (Y:=observed Q.run.B (fun s => Q.t s-T)) (Eventually.of_forall (fun _ => rfl))
    dt (Or.inl (pos s hs)) (deriv Q.t s) x
  have eqd : deriv (fun v => Q.t v-T) s = deriv Q.t s :=
    ((Q.st.differentiable (by simp) s).hasDerivAt.sub_const T).deriv
  rw [eqd,sub_self,zero_mul,add_zero] at eq
  exact eq.symm

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.slice_family

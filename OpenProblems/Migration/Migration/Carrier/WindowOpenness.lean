import Migration.Carrier.InitialContinuity

/-! # A common separating line persists under simultaneous perturbations of both slices -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {A : Type} [TopologicalSpace A] {F : A → ℝ → ℂ} {t : A}

theorem Window.open_both {G : A → ℝ → ℂ} (w : Window v r B a (F t) (G t))
    (h : Track F) (j : Continuous (Function.uncurry G)) :
    ∀ᶠ s in 𝓝 t, Window v r B a (F s) (G s) := by
  have m : Continuous (fun s => r + B*length (F s) + a) :=
    (continuous_const.add (continuous_const.mul h.length)).add continuous_const
  have k := ((extrema w.unit h.cont).1.continuousAt (x := t)).eventually (gt_mem_nhds w.low)
  filter_upwards [k,h.embedded w.init,
    m.continuousAt.eventually_lt (extrema w.unit j).2.continuousAt w.high] with s l e d
  exact ⟨w.unit,e,j.comp (continuous_const.prodMk continuous_id),l,d⟩

theorem Window.open_start (w : Window v r B a (F t) Y) (h : Track F) :
    ∀ᶠ s in 𝓝 t, Window v r B a (F s) Y :=
  Window.open_both (G := fun _ => Y) w h (w.last.comp continuous_snd)

theorem Window.open_end {G : A → ℝ → ℂ} (w : Window v r B a X (G t))
    (j : Continuous (Function.uncurry G)) :
    ∀ᶠ s in 𝓝 t, Window v r B a X (G s) := by
  apply Window.open_both (F := fun _ => X) w _ j
  exact ⟨fun _ => w.init.per,fun _ => w.init.reg,w.init.reg.continuous.comp continuous_snd,
    (w.init.reg.continuous_deriv le_rfl).comp continuous_snd⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.Window.open_both
#print axioms MigrationGeometry.Carrier.Gap.Window.open_end

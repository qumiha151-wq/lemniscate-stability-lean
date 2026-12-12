import PenalizedMigration.EnergyDissipation
import PenalizedMigration.EnergyTransfer

/-! The transfer only needs smooth physical existence and a finite-interval
change of labels. There is no assumption about reaching a common native time. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

open LengthGrowth.ActualFlow

/-- Compatibility of a physical trajectory with its uniform parametrization
on each finite physical interval. -/
def UniformLabels (Y : Path) (Z : ForwardImmersion) (μ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ X : Path, X.Evolves (clock Z t) ∧ Path.Launch X Y ∧
    (X.atTime 0).μ = μ ∧ Covers Z 0 (X.atTime 0) ∧ Covers Z t (X.atTime (clock Z t))

def GlobalSolutions (Y : Path) : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ Z : ForwardImmersion, IsPenalized Z μ ∧ UniformLabels Y Z μ

theorem GlobalSolutions.available {Y : Path} (h : GlobalSolutions Y)
    {T : ℝ} (ht : 0 < T) : Available Y T := by
  intro δ hδ
  obtain ⟨Z,hZ,hg⟩ := h δ hδ
  obtain ⟨t,ht',_,target⟩ := clock_reaches hZ hδ ht
  obtain ⟨X,hX,h0,hμ,first,last⟩ := hg t ht'
  rw [target] at hX last
  exact ⟨X,hX,h0,by rw [hμ]; exact ⟨hδ,le_rfl⟩,Z,t,ht',by rw [hμ]; exact hZ,first,last⟩

/-- A strict free crossing propagates to all positive penalties under
geometric existence and uniform relabelling alone. -/
theorem physical_transfer {Y : Path} {T : ℝ} (hy : Y.Evolves T) (ht : 0 < T)
    (hf : (Y.atTime 0).μ = 0) (early : Above (Y.atTime 0)) (late : Below (Y.atTime T))
    (h : GlobalSolutions Y) (rate : ℝ) (hp : 0 < rate) :
    ∃ Z : ForwardImmersion, IsPenalized Z rate ∧ Crosses Z :=
  transfer hy ht hf early late (h.available ht) rate hp

end PenalizedMigration.AngleEnergy

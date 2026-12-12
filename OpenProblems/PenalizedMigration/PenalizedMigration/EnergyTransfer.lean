import PenalizedMigration
import PenalizedMigration.EnergyPersistence

/-! Transfer to the real material-coordinate equation. The geometric existence and
uniform parametrization of representatives are the remaining external inputs. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

open LengthGrowth.ActualFlow

/-- On a given time slice, the height in uniform labels has the prescribed
derivative and centre, and covers every material height. -/
def Covers (Z : ForwardImmersion) (t : ℝ) (X : Slice) : Prop :=
  ∃ y : ℝ → ℝ, (∀ x, HasDerivAt y (X.L * sin (X.q x)) x) ∧ av y = X.c ∧
    ∀ u, ∃ x ∈ Icc (0:ℝ) 1, (Z.position t u).im = y x

theorem Covers.at_label {Z : ForwardImmersion} {t : ℝ} {X : Slice}
    (h : Covers Z t X) (u : ℝ) :
    ∃ x ∈ Icc (0:ℝ) 1, (Z.position t u).im = X.height x := by
  obtain ⟨y,dy,hc,he⟩ := h
  obtain ⟨x,hx,hu⟩ := he u
  exact ⟨x,hx,hu.trans (Slice.recover dy hc x)⟩

/-- Arbitrarily small positive penalties admit normalized representatives from
the same initial data through native time T. This is a geometric existence input.
No convergence or smallness of the terminal error occurs in it. -/
def Available (Y : Path) (T : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ X : Path, X.Evolves T ∧ Path.Launch X Y ∧
    (X.atTime 0).μ ∈ Ioc (0:ℝ) δ ∧
    ∃ (Z : ForwardImmersion) (t : ℝ), 0 < t ∧ IsPenalized Z (X.atTime 0).μ ∧
      Covers Z 0 (X.atTime 0) ∧ Covers Z t (X.atTime T)

/-- Every positive penalty admits a strictly migrating solution, conditional
on a free crossing in the stated gauge and availability of smooth solutions.
The observation times in the physical equations may differ. -/
theorem transfer {Y : Path} {T : ℝ} (hy : Y.Evolves T) (ht : 0 < T)
    (hf : (Y.atTime 0).μ = 0) (early : Above (Y.atTime 0)) (late : Below (Y.atTime T))
    (existence : Available Y T) (rate : ℝ) (hp : 0 < rate) :
    ∃ Z : ForwardImmersion, IsPenalized Z rate ∧ Crosses Z := by
  obtain ⟨δ,hδ,stable⟩ := Path.persistence hy ht hf early late
  obtain ⟨X,hX,h0,hμ,Z,t,hpos,flow,first,last⟩ := existence δ hδ
  obtain ⟨ha,hb⟩ := stable X hX h0 (by rw [abs_of_pos hμ.1]; exact hμ.2)
  refine every_positive_penalty hμ.1 flow ⟨t,hpos,?_,?_⟩ rate hp
  · intro u
    obtain ⟨x,hx,h⟩ := first.at_label u
    rw [h]
    exact ha x hx
  · intro u
    obtain ⟨x,hx,h⟩ := last.at_label u
    rw [h]
    exact hb x hx

end PenalizedMigration.AngleEnergy

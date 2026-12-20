import SolitonClassification.Reflection.JourneyData

/-! # From the two endpoint equations to a sequence of globally reflected solutions -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Reflection
open SlowStress

structure Sequence (a : ℝ) (P : ℕ → Journey) : Prop where
  ratio : a∈Ioo (0:ℝ) 1
  index : ∀ᶠ j in atTop, (P j).j=j
  shape : Tendsto (fun j => (P j).t) atTop (𝓝 a)
  height : Tendsto (fun j => (P j).H) atTop (𝓝 (quarterMass a))
  paths : ∃ Z : Path State, EqOn (slice Z ⊤) (reference a (quarterMass a)) (Icc 0 1) ∧
    ∀ᶠ j in atTop, (P j).z=slice Z j

theorem Realized.sequence {a : ℝ} {T u H : Data ℝ} {Z : Path State}
    (h : Realized a T u H Z) :
    ∃ P : ℕ → Journey, Sequence a P ∧
      ∀ᶠ j in atTop, (P j).turn=rotation (slice Z j) := by
  classical
  let B (j : ℕ) := 0<j ∧ Hits (u j) (H j) j (slice Z j)
  have k : ∀ᶠ j in atTop, B j := h.actual.mono fun _ p => ⟨p.1,p.2.2.1⟩
  obtain ⟨n,v⟩ := k.exists
  let G (j : ℕ) (p : B j) : Journey := ⟨j,p.1,u j,H j,slice Z j,p.2⟩
  let P (j : ℕ) := if p : B j then G j p else G n v
  have b : ∀ᶠ j in atTop, (P j).j=j ∧ (P j).t=u j ∧ (P j).H=H j ∧ (P j).z=slice Z j := by
    filter_upwards [k] with j p
    rw [show P j=G j p from dif_pos p]
    exact ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨P,⟨h.ratio,b.mono fun _ w => w.1,?_,?_,⟨Z,h.top,b.mono fun _ w => w.2.2.2⟩⟩,?_⟩
  · have y := (u.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
    rw [h.root] at y
    exact y.congr' (b.mono fun _ w => w.2.1.symm)
  · have y := (H.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
    rw [h.graph] at y
    exact y.congr' (b.mono fun _ w => w.2.2.1.symm)
  exact b.mono fun _ w => congrArg rotation w.2.2.2

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.Realized.sequence

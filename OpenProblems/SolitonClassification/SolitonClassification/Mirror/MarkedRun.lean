import SolitonClassification.Mirror.SignedProfile

/-! # A single sequence of global journeys for each choice of marked data -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Mirror
open Reflection SlowStress

structure Run (σ a : ℝ) (n : ℕ) (P : ℕ → Journey) : Prop where
  sign : Sign σ
  axis : Axis a
  quarters : 0<n
  index : ∀ᶠ j in atTop, (P j).j=j
  angle : ∀ᶠ j in atTop, (P j).turn=angleGoal σ n
  shape : Tendsto (fun j => (P j).t) atTop (𝓝 (σ*a))
  height : Tendsto (fun j => (P j).H) atTop (𝓝 (elapsedAt n a))
  paths : ∃ Z : Path State, EqOn (slice Z ⊤) (model σ a (elapsedAt n a)) (Icc 0 1) ∧
    ∀ᶠ j in atTop, (P j).z=slice Z j
  only : ∀ᶠ v in localAt n a, ∀ z, Closes σ n v.1 v.2.1 v.2.2 z →
    σ*v.2.1=(P v.1).t ∧ v.2.2=(P v.1).H

theorem construct {σ a : ℝ} (h : Sign σ) (i : Axis a) {n : ℕ} (d : 0<n) :
    ∃ P, Run σ a n P := by
  classical
  obtain ⟨u,H,Z,w⟩ := select_marks h i d
  let B (j : ℕ) := 0<j ∧ Closes σ n j (u j) (H j) (slice Z j)
  have k : ∀ᶠ j in atTop, B j := w.physical.mono fun _ e => ⟨e.1,e.2.2⟩
  obtain ⟨m,p⟩ := k.exists
  let G (j : ℕ) (v : B j) : Journey := ⟨j,v.1,σ*u j,H j,slice Z j,v.2.1⟩
  let P (j : ℕ) := if z : B j then G j z else G m p
  have b : ∀ᶠ j in atTop, (P j).j=j ∧ (P j).turn=angleGoal σ n ∧
      (P j).t=σ*u j ∧ (P j).H=H j ∧ (P j).z=slice Z j := by
    filter_upwards [k] with j e
    rw [show P j=G j e from dif_pos e]
    exact ⟨rfl,e.2.2,rfl,rfl,rfl⟩
  refine ⟨P,h,i,d,b.mono fun _ e => e.1,b.mono fun _ e => e.2.1,?_,?_,
    ⟨Z,w.reference,b.mono fun _ e => e.2.2.2.2⟩,?_⟩
  · have y := (u.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
    rw [w.root] at y
    exact (y.const_mul σ).congr' (b.mono fun _ e => e.2.2.1.symm)
  · have y := (H.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
    rw [w.height] at y
    exact y.congr' (b.mono fun _ e => e.2.2.2.1.symm)
  filter_upwards [w.unique,b.prod_mk (show ∀ᶠ _ in 𝓝 (a,elapsedAt n a), True from Eventually.of_forall fun _ => trivial)] with v f e z l
  rw [(f z l).1,(f z l).2,e.1.2.2.1,e.1.2.2.2.1]
  exact ⟨rfl,rfl⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.construct

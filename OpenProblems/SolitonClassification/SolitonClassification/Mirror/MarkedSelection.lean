import SolitonClassification.Mirror.IsolatedMarks

/-! # Existence and local uniqueness in all four marked problems for every fixed positive turn count -/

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

structure SelectedMarks (σ : ℝ) (n : ℕ) (a : ℝ) (u H : Data ℝ) (Z : Path State) : Prop where
  sign : Sign σ
  axis : Axis a
  turns : 0<n
  root : u ⊤=a
  height : H ⊤=elapsedAt n a
  reference : EqOn (slice Z ⊤) (model σ a (elapsedAt n a)) (Icc 0 1)
  physical : ∀ᶠ j : ℕ in atTop, 0<j ∧ 0<u j ∧ Closes σ n j (u j) (H j) (slice Z j)
  unique : UniqueNear σ n a u H

theorem select_marks {σ a : ℝ} (h : Sign σ) (i : Axis a) {n : ℕ} (d : 0<n) :
    ∃ (u H : Data ℝ) (Z : Path State), SelectedMarks σ n a u H Z := by
  obtain ⟨N,g,Y,w⟩ := patch h i.1 i.2.1 d
  obtain ⟨u,r,b,k,o⟩ := w.second h i d
  have v := w.smooth.self_of_nhds
  have l := (u.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
  rw [k] at l
  have y : ContinuousAt g (u ⊤) := k.symm ▸ v.height.continuousAt
  have t : ContinuousAt Y (u ⊤) := k.symm ▸ v.smooth.continuousAt
  let H := diagonal (.id Index) (insertRoot u y)
  let Z := diagonalPath (insertRoot u t)
  have e (m : Index) : slice Z m=slice (Y (u m)) m := rfl
  have z : H ⊤=elapsedAt n a := by change g (u ⊤) ⊤=_;rw [k,v.limit]
  have p : slice Z ⊤ 1=orient σ (endpoint n a) := by rw [e,k,v.at_end h]
  refine ⟨u,H,Z,h,i,d,k,z,?_,?_,w.isolated h b (fun _ => rfl) (o.mono fun _ q => q.2)⟩
  · rw [e,k];exact v.top h
  filter_upwards [l.eventually w.smooth,eventually_ge_atTop N,eventually_gt_atTop 0,
    real_late h i z p,o] with j c m j₀ f s
  refine ⟨j₀,c.pos,detect h (c.hit _ (by change (N : Index) ≤ ↑j;exact_mod_cast m)) j₀ ?_ f.1 f.2⟩
  have q := s.1
  rw [reading,last_eq] at q
  exact q

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.select_marks

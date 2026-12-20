import SolitonClassification.Reflection.SecondShooting

/-! # Realizing a prescribed turn sequence by a compact family of exact flights -/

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

def insertRoot {E : Type} [TopologicalSpace E] {g : ℝ → E} (u : Data ℝ)
    (h : ContinuousAt g (u ⊤)) : Data E :=
  ⟨fun n => g (u n),continuous_index (h.tendsto.comp
    ((u.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top))⟩

def rotation (z : ℝ → State) := 2*(z 1).2.1.2

structure Realized (a : ℝ) (T u H : Data ℝ) (Z : Path State) : Prop where
  ratio : a∈Ioo (0:ℝ) 1
  root : u ⊤=a
  graph : H ⊤=quarterMass a
  top : EqOn (slice Z ⊤) (reference a (quarterMass a)) (Icc 0 1)
  actual : ∀ᶠ j : ℕ in atTop, 0<j ∧ u j∈Ioo (0:ℝ) 1 ∧ Hits (u j) (H j) j (slice Z j) ∧
    j^2*(rotation (slice Z j)/π-1)=T j

theorem realize {a : ℝ} {T : Data ℝ} (i : a∈Ioo (0:ℝ) 1) (d : deriv angle a≠0)
    (e : angle a=T ⊤) :
    ∃ (u H : Data ℝ) (Z : Path State), Realized a T u H Z := by
  obtain ⟨N,g,z,A,_,p⟩ := turn_family i
  obtain ⟨u,_,_,f,q⟩ := level_roots (p.mono fun _ m => m.smooth)
    (p.mono fun _ m => m.limit) i.1 d e
  have v := p.self_of_nhds.arcs
  have w : ContinuousAt g (u ⊤) := f.symm ▸ v.height.continuousAt
  have b : ContinuousAt z (u ⊤) := f.symm ▸ v.smooth.continuousAt
  have l := (u.continuous.tendsto ⊤).comp ENat.tendsto_natCast_nhds_top
  rw [f] at l
  let H := diagonal (.id Index) (insertRoot u w)
  let Z := diagonalPath (insertRoot u b)
  have s (n : Index) : slice Z n=slice (z (u n)) n := rfl
  refine ⟨u,H,Z,i,f,?_,?_,?_⟩
  · change g (u ⊤) ⊤=_
    rw [f,v.graph]
  · rw [s,f];exact v.top
  filter_upwards [l.eventually p,q,eventually_ge_atTop N,eventually_gt_atTop 0]
    with j h r n y
  rw [s]
  exact ⟨y,h.arcs.ratio,h.arcs.arc j (by exact_mod_cast n),(h.formula j n).symm.trans r.1⟩

end Reflection

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Reflection.realize

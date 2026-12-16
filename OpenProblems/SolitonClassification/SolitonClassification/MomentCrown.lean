import SolitonClassification.MomentFrame

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Marked
variable (m : Marked) {s t : ℝ}

/-- Marks which are identical in the three coordinates produce the same
normalized data, even if several traversals attain the maximum. -/
def TopAt (s : ℝ) : Prop :=
  ∀ t, m.curve.k t ≤ m.curve.k s ∧
    (m.curve.k t = m.curve.k s → m.along t ≤ m.along s ∧
      (m.along t = m.along s → m.across t ≤ m.across s))

def triple (s : ℝ) := (m.curve.k s,m.along s,m.across s)

theorem triple_period : Function.Periodic m.triple m.curve.period := by
  intro t
  simp only [triple,m.curve.periodic_k t,m.along_period t,m.across_period t]

theorem top_exists : ∃ s, m.TopAt s := by
  let A := Icc 0 m.curve.period
  have k : IsCompact A := isCompact_Icc
  obtain ⟨x,hx,kx⟩ := k.exists_isMaxOn
    ⟨0,le_rfl,m.curve.period_pos.le⟩ m.curve.continuous_k.continuousOn
  let B := A ∩ {t | m.curve.k t = m.curve.k x}
  have b : IsCompact B := k.inter_right (isClosed_eq m.curve.continuous_k continuous_const)
  obtain ⟨y,hy,ky⟩ := b.exists_isMaxOn ⟨x,hx,rfl⟩ m.along_cont.continuousOn
  let C := B ∩ {t | m.along t = m.along y}
  have c : IsCompact C := b.inter_right (isClosed_eq m.along_cont continuous_const)
  obtain ⟨z,hz,kz⟩ := c.exists_isMaxOn ⟨y,hy,rfl⟩ m.across_cont.continuousOn
  refine ⟨z,fun t => ?_⟩
  obtain ⟨u,hu,eq⟩ := m.triple_period.exists_mem_Ico₀ m.curve.period_pos t
  have w : u ∈ A := ⟨hu.1,hu.2.le⟩
  have K : m.curve.k t=m.curve.k u := congrArg Prod.fst eq
  have U : m.along t=m.along u := congrArg (fun v => v.2.1) eq
  have W : m.across t=m.across u := congrArg (fun v => v.2.2) eq
  have Z : m.curve.k z=m.curve.k x := hz.1.2
  have Y : m.along z=m.along y := hz.2
  rw [K,U,W,Z,Y]
  refine ⟨kx w,fun h => ⟨ky ⟨w,h⟩,fun a => kz ⟨⟨w,h⟩,a⟩⟩⟩

theorem top_same (a : m.TopAt s) (b : m.TopAt t) :
    m.curve.k s=m.curve.k t ∧ m.along s=m.along t ∧ m.across s=m.across t := by
  have h := le_antisymm (b s).1 (a t).1
  have g := le_antisymm ((b s).2 h).1 ((a t).2 h.symm).1
  exact ⟨h,g,le_antisymm (((b s).2 h).2 g) (((a t).2 h.symm).2 g.symm)⟩

theorem top_stationary (a : m.TopAt s) : m.curve.v s=0 := by
  have l : IsLocalMax m.curve.k s := Eventually.of_forall fun t => (a t).1
  exact l.hasDerivAt_eq_zero (m.curve.dk s)

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.top_exists
#print axioms ClosedSimilarity.ShapeMoments.Marked.top_same
#print axioms ClosedSimilarity.ShapeMoments.Marked.top_stationary

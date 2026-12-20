import SolitonClassification.Reflection.SmoothShooting

/-! # One smooth parameter family realizing any prescribed converging targets -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Shooting
open Family.Pointwise
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set (Z × ℝ)} {F : Z × ℝ → Data ℝ} {a : Z} {b : ℝ}

variable [CompleteSpace Z]

theorem fixed (s : ∀ᶠ u in 𝓝 (a,b), ContDiffAt ℝ ∞ F u) (d : slope F a b ⊤≠0)
    {T : Data ℝ} (m : F (a,b) ⊤=T ⊤) :
    ∃ (N : ℕ) (g : Z → Data ℝ) (r c : ℝ), 0<r ∧ 0<c ∧ g a ⊤=b ∧
      ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ g z ∧
        ∀ n : Index, (N:Index)≤n → Root F univ r c b (z,T) (g z) n := by
  obtain ⟨U,h,i,k⟩ := mem_nhds_iff.mp s
  have t : ContDiffOn ℝ ∞ F U := by
    intro x e
    have g : ContDiffAt ℝ ∞ F x := h e
    exact g.contDiffWithinAt
  obtain ⟨N,G,r,c,j,v,y,p⟩ := shoot i t k d m
  have w : ContDiff ℝ ∞ (fun z : Z => (z,T)) := contDiff_id.prodMk contDiff_const
  refine ⟨N,fun z => G (z,T),r,c,j,v,y,?_⟩
  filter_upwards [(w.continuous.tendsto _).eventually p] with z f
  refine ⟨f.1.comp z w.contDiffAt,fun n l => ?_⟩
  exact ⟨mem_univ _,(f.2 n l).near,(f.2 n l).equation,(f.2 n l).error⟩

theorem zero (s : ∀ᶠ u in 𝓝 (a,b), ContDiffAt ℝ ∞ F u) (d : slope F a b ⊤≠0)
    (m : F (a,b) ⊤=0) :
    ∃ (N : ℕ) (g : Z → Data ℝ), g a ⊤=b ∧ ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ g z ∧
      ∀ n : Index, (N:Index)≤n → F (z,g z n) n=0 := by
  obtain ⟨N,g,_,_,_,_,e,p⟩ := fixed (T:=0) s d m
  refine ⟨N,g,e,?_⟩
  filter_upwards [p] with z h
  exact ⟨h.1,fun n l => (h.2 n l).equation⟩

end Shooting

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.fixed
#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.zero

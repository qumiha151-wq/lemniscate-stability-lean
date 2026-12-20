import SolitonClassification.Mirror.AxisHeights

/-! # Smooth reflected sections at arbitrary nonzero quarter count for both orientations -/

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

structure Chart (σ : ℝ) (n N : ℕ) (g : Heights) (Z : Pieces) (t : ℝ) : Prop where
  pos : 0<t
  height : ContDiffAt ℝ ∞ g t
  limit : g t ⊤=elapsedAt n t
  smooth : ContDiffAt ℝ ∞ Z t
  hit : ∀ j : Index, (N:Index)≤j → Hits (σ*t) (g t j) j (slice (Z t) j)

structure Patch (σ : ℝ) (n N : ℕ) (g : Heights) (Z : Pieces) (a : ℝ) : Prop where
  smooth : ∀ᶠ t in 𝓝 a, Chart σ n N g Z t
  unique : ∀ᶠ v in 𝓝 (a,elapsedAt n a), ∀ j : Index, (N:Index)≤j →
    ∀ z, Hits (σ*v.1) v.2 j z → v.2=g v.1 j

theorem elapsed_pos {n : ℕ} (d : 0<n) (a : ℝ) :
    0<elapsedAt n a := mul_pos (by exact_mod_cast d) (quarterMass_pos a)

theorem patch {σ a : ℝ} (h : Sign σ) (i : 0<a) (e : a≠1) {n : ℕ} (d : 0<n) :
    ∃ (N : ℕ) (g : Heights) (Z : Pieces), Patch σ n N g Z a := by
  obtain ⟨N,S,p⟩ := runs h i (elapsedAt n a)
  obtain ⟨M,g,u,b⟩ := heights h i e n p
  have k := u.mono fun _ s => onGraph_cd s.1
  have y : ∀ᶠ v in 𝓝 (onGraph g a ⊤), ContDiffAt ℝ ∞ S v ∧ (Active σ N S v ∧ 0<v.2) := by
    rw [onGraph,assemble_apply,constant_apply,u.self_of_nhds.2.1]
    filter_upwards [p,(continuous_snd.tendsto (a,elapsedAt n a)).eventually
      (lt_mem_nhds (elapsed_pos d a))] with v l r
    exact ⟨l.2.1,l,r⟩
  obtain ⟨L,Z,w⟩ := substitute_path (p:=fun v => Active σ N S v ∧ 0<v.2) k y
  refine ⟨max N (max M L),g,Z,?_,?_⟩
  · filter_upwards [u,w,lt_mem_nhds i] with t c f j
    refine ⟨j,c.1,c.2.1,f.1,fun m l => ?_⟩
    obtain ⟨l₁,l₂⟩ := beyond l
    obtain ⟨l₃,l₄⟩ := beyond l₂
    obtain ⟨v,s,d₀⟩ := f.2 m l₄
    have eq : slice (Z t) m=slice (S (t,g t m)) m := funext fun x => v (clip x)
    rw [eq]
    refine ⟨d₀,s.2.2 m l₁,?_⟩
    have r := c.2.2 m l₃
    rw [sectionX,last_eq] at r
    exact r
  filter_upwards [b] with v q j m z l
  exact q j (beyond (beyond m).2).1 z l

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.patch

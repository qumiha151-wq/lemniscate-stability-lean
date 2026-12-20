import SolitonClassification.Mirror.TransverseAxes

/-! # Shooting to the selected axis with a uniqueness neighbourhood for all real flights -/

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

theorem elapsed_c (n : ℕ) : Continuous (elapsedAt n) := continuous_const.mul Reflection.mass_cont

def Valid (σ : ℝ) (n N : ℕ) (S : Flights) (g : Heights) (a : ℝ) :=
  (∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ g t ∧ g t ⊤=elapsedAt n t ∧
    ∀ j : Index, (N:Index)≤j → sectionX S (t,g t j) j=0) ∧
  ∀ᶠ v in 𝓝 (a,elapsedAt n a), ∀ j : Index, (N:Index)≤j →
    ∀ z, Hits (σ*v.1) v.2 j z → v.2=g v.1 j

theorem heights {σ a : ℝ} (h : Sign σ) (i : 0<a) (e : a≠1) (n : ℕ)
    {N : ℕ} {S : Flights} (p : ∀ᶠ v in 𝓝 (a,elapsedAt n a), Active σ N S v) :
    ∃ (M : ℕ) (g : Heights), Valid σ n M S g a := by
  have q : sectionX S (a,elapsedAt n a) ⊤=0 :=
    (p.self_of_nhds.horizontal h).trans (axis_x i n)
  obtain ⟨L,g,r,c,d,k,_,b⟩ := Shooting.fixed (T:=0)
    (p.mono fun _ y => y.x_cd) (shooting_ne i h e n p) q
  refine ⟨max N L,g,?_,?_⟩
  · have t := (continuous_id'.prodMk (elapsed_c n)).tendsto a
    filter_upwards [b,t.eventually p,((elapsed_c n).tendsto a).eventually
      (Metric.ball_mem_nhds _ d)] with x w v l
    have u : sectionX S (x,elapsedAt n x) ⊤=0 := (v.horizontal h).trans (axis_x v.1 n)
    exact ⟨w.1,(w.2 ⊤ le_top).unique k l u,
      fun j m => (w.2 j (beyond m).2).equation⟩
  filter_upwards [p,(continuous_fst.tendsto (a,elapsedAt n a)).eventually b,
    (continuous_snd.tendsto (a,elapsedAt n a)).eventually (Metric.ball_mem_nhds _ d)]
    with v u f y j m z l
  apply Eq.symm
  apply (f.2 j (beyond m).2).unique k y
  have r := Sampler.Solves.unique (u.2.2 j (beyond m).1) l.solves region_open field_cd
  change sectionX S v j=0
  rw [sectionX,last_eq,r (right_mem_Icc.mpr zero_le_one)]
  exact l.hit

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.heights

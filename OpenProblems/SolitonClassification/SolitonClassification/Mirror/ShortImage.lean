import SolitonClassification.Mirror.AbsoluteCount

/-! # High short profiles with a common absolute winding and inflection count are similar -/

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

open ShapeMoments.Shooting

theorem short_class :
    ∃ R : ℝ, ∀ (p q : Profile) (N M : ℕ), R≤p.H → R≤q.H →
      p.TwoRoots → q.TwoRoots → Counted N M p → Counted N M q →
      p.H=q.H ∧ Related (range p.X) (range q.X) := by
  obtain ⟨A,r⟩ := counted_return
  obtain ⟨B,k⟩ := angle_rigidity
  refine ⟨max A B,fun p q N M b c i j v w => ?_⟩
  obtain ⟨t,m,e⟩ := r p _ _ (le_of_max_le_left b) i v
  obtain ⟨u,n,f⟩ := r q _ _ (le_of_max_le_left c) j w
  rcases abs_eq_abs.mp (e.trans f.symm) with d|d
  · rw [d] at m
    obtain ⟨_,x,y⟩ := k p q (le_of_max_le_right b) (le_of_max_le_right c) _ m n
    exact ⟨x,image_of_same y⟩
  rw [d] at m
  have h : B≤(conjugate q).H := (Conj.height q).symm ▸ le_of_max_le_right c
  obtain ⟨_,x,y⟩ := k p (conjugate q) (le_of_max_le_right b) h _ m (Conj.reflects q n)
  exact ⟨x.trans (Conj.height q),(image_of_same y).trans (Conj.related q).symm⟩

theorem turn_small (N : ℕ) : Tendsto (shortTurn N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem short_exists (B : ℝ) {N : ℕ} (d : 0<N) :
    ∀ᶠ M in atTop, Nat.Coprime N M → ∃ p : Profile, B<p.H ∧ RealCycle p M N := by
  obtain ⟨R,u,j,i,k⟩ := unique_rational B
  filter_upwards [(turn_small N).eventually (Metric.ball_mem_nhds _ i),eventually_gt_atTop 0]
    with M b c h
  rw [Real.dist_eq,sub_zero] at b
  have e : (M:ℝ)*shortTurn N M=((N:ℤ):ℝ)*(2*π) := by
    rw [shortTurn,Int.cast_natCast,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨p,f,v,_⟩ := k _ _ _ (by unfold shortTurn;positivity) b c h.symm.isCoprime e
  exact ⟨p,j.trans_lt f,v⟩

end Mirror

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.short_class
#print axioms ClosedSimilarity.Limits.Selected.Family.Mirror.short_exists

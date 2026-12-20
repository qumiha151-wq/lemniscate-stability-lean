import SolitonClassification.Reflection.TailTargets

/-! # The uniform simple-root theorem for moving targets -/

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

structure Root (F : Z × ℝ → Data ℝ) (U : Set (Z × ℝ)) (r c : ℝ) (b : ℝ)
    (v : Base Z) (g : Data ℝ) (n : Index) : Prop where
  domain : (v.1,g n)∈U
  near : g n∈Metric.ball b r
  equation : F (v.1,g n) n=v.2 n
  error : ∀ y∈Metric.ball b r, c*‖g n-y‖≤‖F (v.1,y) n-v.2 n‖

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem Root.unique {r c : ℝ} {v : Base Z} {g : Data ℝ} {n : Index}
    (l : Root F U r c b v g n) (k : 0<c) {y : ℝ}
    (y₀ : y∈Metric.ball b r) (e : F (v.1,y) n=v.2 n) : g n=y := by
  have h := l.error y y₀
  rw [e,sub_self,norm_zero] at h
  by_contra j
  exact (mul_pos k (norm_pos_iff.mpr (sub_ne_zero.mpr j))).not_ge h

variable [CompleteSpace Z]

theorem shoot (i : IsOpen U) (s : ContDiffOn ℝ ∞ F U) (h : (a,b)∈U)
    (d : slope F a b ⊤≠0) {T : Data ℝ} (m : F (a,b) ⊤=T ⊤) :
    ∃ (N : ℕ) (g : Base Z → Data ℝ) (r c : ℝ), 0<r ∧ 0<c ∧ g (a,T) ⊤=b ∧
      ∀ᶠ v in 𝓝 (a,T), ContDiffAt ℝ ∞ g v ∧
        ∀ n : Index, (N:Index)≤n → Root F U r c b v (g v) n := by
  obtain ⟨M,r,c,j,k,p⟩ := separation (s.contDiffAt (i.mem_nhds h)) d
  obtain ⟨N,g,y⟩ := shift_targets i s h d m j
  have u : ∀ᶠ v in 𝓝 (a,T), ContDiffAt ℝ ∞ g v ∧
      ∀ n : Index, (max M N:ℕ)≤n → Root F U r c b v (g v) n := by
    filter_upwards [y,(continuous_fst.tendsto (a,T)).eventually p] with v l e
    refine ⟨l.1,fun n t => ?_⟩
    have l₁ : (M:Index)≤n := le_trans (by exact_mod_cast le_max_left M N) t
    have l₂ : (N:Index)≤n := le_trans (by exact_mod_cast le_max_right M N) t
    obtain ⟨x,w,o⟩ := l.2 n l₂
    refine ⟨x,w,o,fun z b1 => ?_⟩
    rw [←o,norm_sub_rev (F (v.1,z) n)]
    exact e n l₁ _ w z b1
  exact ⟨_,g,r,c,j,k,(u.self_of_nhds.2 ⊤ le_top).unique k (Metric.mem_ball_self j) m,u⟩

end Shooting

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.shoot
#print axioms ClosedSimilarity.Limits.Selected.Family.Shooting.Root.unique

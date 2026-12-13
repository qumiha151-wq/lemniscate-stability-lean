import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuous partial derivatives on an open time half-plane give the
total derivative. Each coordinate increment is estimated on its own
line, using the maximum norm on the product. -/

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 650000

private theorem smooth_line {u v : ℝ → ℝ} {x y c ε δ : ℝ} (hδ : 0 < δ)
    (hy : dist y x < δ)
    (hd : ∀ z ∈ Metric.ball x δ, HasDerivAt u (v z) z)
    (hb : ∀ z ∈ Metric.ball x δ, ‖v z - c‖ ≤ ε) :
    ‖u y - u x - c*(y-x)‖ ≤ ε * ‖y-x‖ := by
  have hf (z : ℝ) (hz : z ∈ Metric.ball x δ) :
      HasDerivWithinAt (fun r => u r - c*r) (v z - c) (Metric.ball x δ) z := by
    have hl : HasDerivAt (fun r => c*r) c z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul c
    exact ((hd z hz).sub hl).hasDerivWithinAt
  rw [show u y - u x - c*(y-x) = (u y-c*y) - (u x-c*x) by ring]
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf hb (Metric.mem_ball_self hδ) hy

variable {f g h : ℝ → ℝ → ℝ} {a : ℝ} {n : ℕ}

theorem pair_deriv
    (ht : ∀ t, a < t → ∀ z, HasDerivAt (fun r => f r z) (g t z) t)
    (hz : ∀ t, a < t → ∀ z, HasDerivAt (f t) (h t z) z)
    (hg : ContinuousOn (Function.uncurry g) (Ioi a ×ˢ (univ : Set ℝ)))
    (hh : ContinuousOn (Function.uncurry h) (Ioi a ×ˢ (univ : Set ℝ)))
    {p : ℝ × ℝ} (hp : p ∈ Ioi a ×ˢ (univ : Set ℝ)) :
    HasFDerivAt (Function.uncurry f)
      (g p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        h p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have ho := (isOpen_Ioi.prod isOpen_univ).mem_nhds hp
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have he : 0 < ε/2 := by linarith
  have hn : ∀ᶠ q in 𝓝 p, a < q.1 ∧ ‖g q.1 q.2 - g p.1 p.2‖ < ε/2 ∧
      ‖h q.1 q.2 - h p.1 p.2‖ < ε/2 := by
    filter_upwards [ho,(hg.continuousAt ho).tendsto (Metric.ball_mem_nhds _ he),
      (hh.continuousAt ho).tendsto (Metric.ball_mem_nhds _ he)] with q hq hr hs
    rw [mem_preimage,Metric.mem_ball,dist_eq_norm] at hr hs
    exact ⟨hq.1,hr,hs⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
  have hx := max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < δ from hq)
  have hm (r z : ℝ) (hr : dist r p.1 < δ) (hs : dist z p.2 < δ) :=
    hb (show (r,z) ∈ Metric.ball p δ from max_lt hr hs)
  have h₀ : dist p.2 p.2 < δ := by simpa using hδ
  have h₁ := smooth_line (u := fun r => f r p.2) (v := fun r => g r p.2)
    (c := g p.1 p.2) (ε := ε/2) hδ hx.1
    (fun r hr => ht r (hm r p.2 hr h₀).1 p.2)
    (fun r hr => (hm r p.2 hr h₀).2.1.le)
  have h₂ := smooth_line (u := f q.1) (v := h q.1)
    (c := h p.1 p.2) (ε := ε/2) hδ hx.2
    (fun z hs => hz q.1 (hm q.1 z hx.1 hs).1 z)
    (fun z hs => (hm q.1 z hx.1 hs).2.2.le)
  change ‖f q.1 q.2 - f p.1 p.2 -
    (g p.1 p.2 * (q.1-p.1) + h p.1 p.2 * (q.2-p.2))‖ ≤ ε * ‖q-p‖
  rw [show f q.1 q.2 - f p.1 p.2 -
    (g p.1 p.2 * (q.1-p.1) + h p.1 p.2 * (q.2-p.2)) =
    (f q.1 p.2 - f p.1 p.2 - g p.1 p.2*(q.1-p.1)) +
    (f q.1 q.2 - f q.1 p.2 - h p.1 p.2*(q.2-p.2)) by ring]
  have hu : ‖q.1-p.1‖ ≤ ‖q-p‖ := le_max_left _ _
  have hv : ‖q.2-p.2‖ ≤ ‖q-p‖ := le_max_right _ _
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hu he.le,mul_le_mul_of_nonneg_left hv he.le]

theorem smooth_pair
    (ht : ∀ t, a < t → ∀ z, HasDerivAt (fun r => f r z) (g t z) t)
    (hz : ∀ t, a < t → ∀ z, HasDerivAt (f t) (h t z) z)
    (hg : ContDiffOn ℝ n (Function.uncurry g) (Ioi a ×ˢ (univ : Set ℝ)))
    (hh : ContDiffOn ℝ n (Function.uncurry h) (Ioi a ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ (n+1 : ℕ) (Function.uncurry f) (Ioi a ×ˢ (univ : Set ℝ)) := by
  intro p hp
  have ho := (isOpen_Ioi.prod isOpen_univ).mem_nhds hp
  apply ContDiffAt.contDiffWithinAt
  simp only [Nat.cast_succ]
  apply (contDiffAt_succ_iff_hasFDerivAt (n := n)).mpr
  refine ⟨fun q => g q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      h q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ,
    ⟨_,ho,fun _ hq => pair_deriv ht hz hg.continuousOn hh.continuousOn hq⟩,?_⟩
  exact ((hg.contDiffAt ho).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    ((hh.contDiffAt ho).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.pair_deriv
#print axioms LengthGrowth.RotatingFront.Rows.Join.smooth_pair

import SolitonClassification.Ray.RunUniformity

/-! # Uniform macroscopic position and stress, including the endpoints -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Run

variable {L q c : ℝ} {z : ℕ → Run L q c} {Y W : ℝ → ℂ}

theorem return_limit (L q c : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ H : ℝ, ∀ x : Run L q c, H ≤ x.R → ∀ t ∈ Icc 0 endTime,
      ‖x.motion.Y t - (↑(1-γ*t):ℂ)*unitDir x.β‖ < ε ∧
      ‖x.motion.W t + (waveHeight t:ℂ)*unitDir x.β‖ < ε := by
  apply uniform_on isCompact_Icc
  intro z r Y W h a i s _ u
  have p : Tendsto (fun n => (n,s n)) atTop (focus a) := tendsto_id.prodMk u
  have j := bearing_limit r h
  have l := (h.conv.pos a).comp p
  have m := (h.conv.stress a).comp p
  have y := (l.sub (((u.const_mul γ).const_sub 1).ofReal.mul j)).norm
  have w := (m.add (((height_cont.tendsto a).comp u).ofReal.mul j)).norm
  obtain ⟨a1,a2⟩ := h.profile i
  rw [a1,sub_self,norm_zero] at y
  rw [a2,neg_mul,neg_add_cancel,norm_zero] at w
  exact (y.eventually (gt_mem_nhds e)).and (w.eventually (gt_mem_nhds e))

theorem positive_limit {K : Set ℝ} (k : IsCompact K) (i : K ⊆ Ioo 0 endTime)
    (L q c : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ H : ℝ, ∀ x : Run L q c, H ≤ x.R → ∀ t ∈ K,
      0 < ‖x.motion.W t‖ ∧ ‖x.motion.e t + unitDir x.β‖ < ε := by
  apply uniform_on k
  intro z r Y W h a j s _ u
  have p : Tendsto (fun n => (n,s n)) atTop (focus a) := tendsto_id.prodMk u
  have l := h.positive (i j)
  have w := (((h.conv.direction l).comp p).add (bearing_limit r h)).norm
  have t := i j
  have g := h.incoming (fun _ v => h.positive ⟨v.1,v.2.trans_lt t.2⟩) t.1
  rw [g.1,neg_add_cancel,norm_zero] at w
  exact (p.eventually (h.conv.pos_norm l)).and (w.eventually (gt_mem_nhds e))

end Run

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Run.return_limit
#print axioms ClosedSimilarity.Limits.Ray.Run.positive_limit
